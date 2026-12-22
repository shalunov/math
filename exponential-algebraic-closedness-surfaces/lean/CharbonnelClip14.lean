module
public import PfaffGlobalPieces14
public import PfaffCompactLimits14
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel
open EAC.ResultI.Count.HP.Uniform
variable {d K : ℕ}
def CompactCap (d : ℕ) := ∀(K:ℕ)(F:ℕ→Set (Space d)), Antitone F →
  (∀n, IsCompact (F n)) → (∀n,PieceCover K (F n)) → PieceCover K (⋂n,F n)

theorem closure_pieces {X:Type} [TopologicalSpace X] {V:Set X} (h:PieceCover K V) :
    PieceCover K (closure V) := by
  obtain ⟨C,hc,rfl⟩:=h
  exact ⟨fun i=>closure (C i),fun i=>(hc i).closure,closure_iUnion_of_finite C⟩

def tube (S:Set (Space d)) (f g:Space d→ℝ) (R a e:ℝ) :=
  {z∈S | ‖z‖<R ∧ a<g z ∧ |f z|<e}
def slice (S:Set (Space d)) (f g:Space d→ℝ) :=
  {z∈S | f z=0 ∧ 0<g z}

/-- A localized gamma bound for a genuinely sliced closure. Unbounded sets,
unbounded witnesses and a strict open condition are allowed; all three tube
parameters must be controlled *uniformly*. -/
theorem closure_slice {S:Set (Space d)} {f g:Space d→ℝ}
    (hf:Continuous f) (hg:Continuous g)
    (h : ∀R a e:ℝ, 0<a → 0<e → PieceCover K (tube S f g R a e)) :
    PieceCover K (slice (closure S) f g) := by
  classical
  apply cover_of_components
  intro s hs
  choose z hz eq using fun i:↥s=>hs i.val i.property
  obtain ⟨b,hb⟩:=Finite.bddAbove_range (fun i:↥s=>‖z i‖)
  let R:=b+1
  have rpos (i:↥s) : ‖z i‖<R := (hb (mem_range_self i)).trans_lt (lt_add_one b)
  have ev : ∀ᶠ a in 𝓝 (0:ℝ), ∀i:↥s,a<g (z i) :=
    Filter.eventually_all.mpr fun i=>eventually_lt_nhds (hz i).2.2
  obtain ⟨a,ha,ha'⟩:=((show ∀ᶠ a:ℝ in 𝓝[>] 0,0<a from self_mem_nhdsWithin).and
    (ev.filter_mono nhdsWithin_le_nhds)).exists
  let e (n:ℕ) : ℝ := 1 / ((n:ℝ)+1)
  have e_pos (n:ℕ) : 0<e n := by dsimp [e];positivity
  let F (n:ℕ) := closure (tube S f g R a (e n))
  have decr : Antitone F := by
    intro n m hnm
    apply closure_mono
    rintro w ⟨hw,rp,gp,fp⟩
    exact ⟨hw,rp,gp,fp.trans_le (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1))⟩
  have compact (n:ℕ) : IsCompact (F n) := by
    apply (isCompact_closedBall (0:Space d) R).of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_closedBall
    intro w hw;change dist w 0≤R; simpa using hw.2.1.le
  have caps (n:ℕ) : PieceCover K (F n):=closure_pieces (h R a _ ha (e_pos n))
  have cover:=Many14.pieces_compact_inter decr compact caps
  have sub : (⋂n,F n) ⊆ slice (closure S) f g := by
    intro w hw;have mem:=mem_iInter.mp hw
    have inc (n:ℕ) : F n⊆closure S:=closure_mono fun _ ht=>ht.1
    have bd (n:ℕ) : F n⊆{t| |f t|≤e n} :=
      closure_minimal (fun _ ht=>ht.2.2.2.le) (isClosed_le hf.abs continuous_const)
    have low : F 0⊆{t|a≤g t} := closure_minimal (fun _ ht=>ht.2.2.1.le) (isClosed_le continuous_const hg)
    refine ⟨inc 0 (mem 0),?_,lt_of_lt_of_le ha (low (mem 0))⟩
    by_contra hn
    obtain ⟨n,hn'⟩:=exists_nat_one_div_lt (abs_pos.mpr hn)
    exact (not_lt_of_ge (bd n (mem n))) hn'
  apply components_bound cover sub s
  intro C hC;let i:↥s:=⟨C,hC⟩
  refine ⟨z i,mem_iInter.mpr fun n=>?_,eq i⟩
  let O:= {w:Space d|‖w‖<R ∧ a<g w ∧ |f w|<e n}
  have ho:IsOpen O:=(isOpen_lt continuous_norm continuous_const).inter <|
    (isOpen_lt continuous_const hg).inter (isOpen_lt hf.abs continuous_const)
  have mem:z i∈O:=⟨rpos i,ha' i,by rw [(hz i).2.1,abs_zero];exact e_pos n⟩
  apply _root_.mem_closure_iff.mpr
  intro U hU hz'
  obtain ⟨y,⟨hyU,hyO⟩,hyS⟩:=_root_.mem_closure_iff.mp (hz i).1 (U∩O) (hU.inter ho) ⟨hz',mem⟩
  exact ⟨y,hyU,hyS,hyO⟩
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel
end
