import Html2000.Compile

open Html2000

private def readAllStdin : IO String := do
  let stdin ← IO.getStdin
  -- A pipe read can split a multi-byte character between two buffers.
  let mut data := ByteArray.empty
  repeat do
    let buf ← stdin.read 65536
    if buf.isEmpty then break
    data := data ++ buf
  match String.fromUTF8? data with
  | some text => return text
  | none => throw <| IO.userError "Expected a UTF-8 document"

private def printUsage : IO Unit := do
  IO.eprintln "Usage: html2000 [--stats-json] [input.json] [output.html]"
  IO.eprintln "  html2000 <input.json> <output.html>  Compile JSON IR file to HTML 4.01 file"
  IO.eprintln "  html2000 <input.json>                Compile JSON IR file to stdout"
  IO.eprintln "  html2000                             Compile JSON IR from stdin to stdout"
  IO.eprintln "  --stats-json                         Emit transformation stats as JSON on stderr"

def main (args : List String) : IO UInt32 := do
  if args.contains "-h" || args.contains "--help" then
    printUsage
    return 0
  let statsJson := args.contains "--stats-json"
  let posArgs := args.filter (fun a => a != "--stats-json")
  let (inputJsonStr, outPathOpt) ← match posArgs with
    | [] => do
      let s ← readAllStdin
      pure (s, none)
    | [inPath] => do
      let s ← IO.FS.readFile inPath
      pure (s, none)
    | [inPath, outPath] => do
      let s ← IO.FS.readFile inPath
      pure (s, some outPath)
    | _ => do
      printUsage
      return 1
  let doc ← match parseModernDocJson inputJsonStr with
    | .ok d => pure d
    | .error err =>
      IO.eprintln s!"[html2000] JSON/ComputedDOM parse error: {err}"
      return 1
  let stats := collectTransformStats doc
  let compiled := compile doc
  let html := serialize compiled
  match outPathOpt with
  | some outPath => IO.FS.writeFile outPath html
  | none => IO.print html
  let cssClasses := compiled.sheet.size
  let widgets := compiled.microJS.widgets.size
  let linksCount := compiled.links.length
  let textsCount := compiled.visibleTexts.length
  let outBytes := html.utf8ByteSize
  if statsJson then
    IO.eprintln stats.toJsonString
  else
    IO.eprintln s!"[html2000] Compiled '{doc.title}' ({stats.totalNodes} input nodes)"
    IO.eprintln s!"[html2000]   CSS1 classes:         {cssClasses}"
    IO.eprintln s!"[html2000]   Micro-JS widgets:     {widgets} (disclosure={stats.disclosureWidgets}, tabs={stats.tabWidgets})"
    IO.eprintln s!"[html2000]   Layout tables:        flexRow={stats.flexRowToTable}, grid={stats.gridToTable}, float={stats.floatToTable}, centered={stats.centeredToTable}"
    IO.eprintln s!"[html2000]   Transforms:           html5={stats.html5SemanticLowered}, boxSplits={stats.boxModelSplits}, alphaBlends={stats.alphaBlends}, modernInputs={stats.modernInputsLowered}"
    IO.eprintln s!"[html2000]   Safety & pruning:     dropped={stats.droppedHiddenOrScript}, unsafeLinksDropped={stats.unsafeLinksDropped}, images={stats.imagesPreserved}"
    IO.eprintln s!"[html2000]   Links preserved:      {linksCount}"
    IO.eprintln s!"[html2000]   Texts preserved:      {textsCount}"
    IO.eprintln s!"[html2000]   Output size:          {outBytes} bytes (strictly 7-bit US-ASCII)"
  return 0
