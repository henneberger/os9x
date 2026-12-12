/* global V86Starter */
'use strict';

const statusLine = document.getElementById('status');
const delay = (ms) => new Promise((resolve) => setTimeout(resolve, ms));

function enableMouseCapture(screen, emulator) {
  if (!document.body.requestPointerLock && !document.body.mozRequestPointerLock
      && !document.body.webkitRequestPointerLock) return;
  const hint = document.getElementById('mouse-hint');
  const locked = () => document.pointerLockElement || document.mozPointerLockElement || document.webkitPointerLockElement;
  hint.hidden = false;
  screen.addEventListener('click', () => {
    if (!locked()) emulator.lock_mouse();
  });
  const updateHint = () => {
    hint.textContent = locked()
      ? 'Mouse captured. Press Esc to release.'
      : 'Click the screen to capture the mouse.';
  };
  for (const event of ['pointerlockchange', 'mozpointerlockchange', 'webkitpointerlockchange']) {
    document.addEventListener(event, updateHint);
  }
  document.addEventListener('pointerlockerror', () => {
    hint.textContent = 'Mouse capture failed. Click the screen to retry.';
  });
}

function classicNetwork(bus) {
  const worker = new Worker('/classic/network.js', { type: 'module' });
  const channel = new MessageChannel();
  worker.postMessage({ port: channel.port1 }, [channel.port1]);
  bus.register('net0-send', (frame) => channel.port2.postMessage(frame));
  channel.port2.onmessage = ({ data }) => bus.send('net0-receive', data);
  worker.onmessage = ({ data }) => {
    if (data.ready) statusLine.textContent = 'Windows 98 · Internet Explorer';
  };
  worker.onerror = (event) => {
    console.error(event.message, event.filename, event.lineno);
    statusLine.textContent = 'The guest network could not start. Reload to try again.';
  };
  return { destroy() { channel.port2.close(); worker.terminate(); } };
}

async function startClassicBrowser() {
  const [config, state] = await Promise.all([
    fetch('/classic/config.json'),
    fetch('/classic/windows98-state.bin.gz'),
  ]);
  if (!config.ok || !state.ok) throw new Error('Missing guest files');
  const [{ diskSize }, buffer] = await Promise.all([config.json(), state.arrayBuffer()]);
  const screen = document.getElementById('screen');
  screen.querySelector('canvas').hidden = false;
  const emulator = new V86Starter({
    wasm_path: '/classic/v86.wasm',
    screen_container: screen,
    memory_size: 512 * 1024 * 1024,
    vga_memory_size: 16 * 1024 * 1024,
    bios: { url: '/classic/seabios.bin' },
    vga_bios: { url: '/classic/vgabios.bin' },
    hda: { url: '/classic/windows98.img', size: diskSize, async: true },
    initial_state: { buffer },
    preserve_mac_from_state_image: true,
    mac_address: [0, 34, 21, 16, 17, 18],
    network_adapter: classicNetwork,
    disable_speaker: true,
    autostart: false,
  });
  emulator.add_listener('emulator-ready', async () => {
    emulator.run();
    enableMouseCapture(screen, emulator);
    statusLine.textContent = 'Opening Internet Explorer…';
    await delay(500);
    // Refresh the guest's virtual home URL. The virtual network redirects it to OS9X.
    emulator.keyboard_send_scancodes([0x3f, 0xbf]);
  });
  emulator.add_listener('download-error', () => {
    statusLine.textContent = 'The classic browser could not load. Reload to try again.';
  });
}

startClassicBrowser().catch((error) => {
  console.error(error);
  statusLine.textContent = 'The classic browser is unavailable.';
});
