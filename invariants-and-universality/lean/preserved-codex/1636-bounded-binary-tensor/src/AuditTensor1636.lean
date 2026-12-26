import IU1636NamedTensor
import Lean.Util.CollectAxioms
open Lean IU.Model1636 IU.Model1636.Hosts IU.Model1636.Hosts.Binary
#check @Steps.successive
#check @Hosts.successive_cases
#print Steps.ModelData
#print Steps.NamedDecoder
#print Hosts.Borel
#print Hosts.Tables
#print Hosts.Cases
#print IU1645.GroupName.exponent
#print IU1645.GroupName.embedsBy
#print IU1645.TensorName
#print IU1645.TensorName.Laws
#print IU1645.TensorName.embeds
#print IU1645.Problem.Exact
#print Elementary
#print Section.fresh
#print Section.Reads
#print Guest
#print Bounded
#print Binary.host
#print Chart.domain
#print Chart.Represents
#print Chart.Atlas
#print Chart.Presentation
#print tensorsTwo
#print boundedProblem
#print Binary.Model
#check @Section.decompose
#check @Section.embedding
#check @independent_labels
#check @independent_colors
#check @host_laws
#check @universal
#check @Chart.cover
#check @Chart.realize
#check @Chart.named_test
#check @Chart.tensor_read
#check @Chart.pieces_cover
#check @Chart.piece_correct
#check @Chart.presentation
#check @bounded_embeddings
#check @exact_bounded
#check @one_exact
#check @size_gate
#check @no_unrestricted
#check @interpret
#check @successive_bounded
#print axioms Section.decompose
#print axioms Section.embedding
#print axioms universal
#print axioms Chart.presentation
#print axioms bounded_embeddings
#print axioms exact_bounded
#print axioms one_exact
#print axioms no_unrestricted
#print axioms interpret
#print axioms successive_bounded

run_cmd do
  let names := #[`TensorSections1636,
    `TensorBasis1636,
    `TensorEmbedding1636,
    `TensorInputs1636,
    `TensorOutput1636,
    `TensorColumns1636,
    `TensorHost1636,
    `TensorAxes1636,
    `TensorUniversal1636,
    `TensorCharts1636,
    `TensorChartCover1636,
    `TensorChartUnique1636,
    `TensorBorel1636,
    `TensorMap1636,
    `TensorParity1636,
    `TensorAddition1636,
    `TensorPresentation1636,
    `TensorBound1636,
    `TensorBoundary1636,
    `IU1636NamedTensor]
  let env ← getEnv
  let mut files : Nat := 0
  let mut consts : Nat := 0
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for m in env.header.moduleNames, d in env.header.moduleData do
    unless names.contains m do continue
    files := files + 1
    if d.constNames.isEmpty then throwError "Empty module {m}"
    for c in d.constNames.qsort Name.lt do
      unless env.contains c do throwError "No declaration for {c}"
      let axs ← collectAxioms c
      IO.println s!"{m}\t{c}\t{axs}"
      for a in axs do
        unless allowed.contains a do throwError "Unexpected axiom {a} in {c}"
      consts := consts + 1
  unless files == names.size do throwError "Wrong module count {files}"
  IO.println s!"Checked {consts} declarations in {files} new modules."
