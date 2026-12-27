import IU891BudgetCount
import IU891BudgetCuts

/-! Finite disjoint additivity inside M. For induction the Borel sigma
    family is a fixed internal parameter, and both the counting map and
    the rational bound are part of the first-order invariant. -/
open IU823FO IU881 Classical
open IU881.Freeze IU881.Shift
open IU862.Native.Bridge (bits bits_spec encode encode_binary encode_decode
  decode decode_encode binary_iff vDecode)
open IU.SmallTests (MapTo Get Sub BorelSet Borels Probability PositiveAt OuterNull
  Cylinder DisjointIn JoinSet)
open IU821FO (pow pow_pos stretch)
noncomputable section
namespace IU891.Timed.Budget
universe u
attribute [local instance] IU891.Timed.structureOf
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5400
variable {M : Model.{u}} {X Y O a b c d f g s t r w x y μ : M.obj}
variable {n i j k l m : N M} {z : Real M}
variable {Γ : Type u} {A : Ctx M Γ} {L Q : Γ → M.obj} {p q : Γ → N M}


theorem posD (ha : V A L) (hi : Num A p) (μ d : M.obj) :
    D A (fun t => PositiveAt μ (L t) (p t).v d) := by
  simp only [PositiveAt,get_iff]
  apply D.ex
  exact ((ha.up.ord (V.last _)).mem (V.const μ)).and
    ((hi.up.v.ord (V.const d)).mem (V.last _))

theorem empty_borel (M : Model.{u}) : BorelSet M.empty (bits M) M.omega :=
  BorelSet.diff (a:=bits M)
    (fun x => iff_of_false (M.empty_spec x) fun e => e.2 e.1)
    ⟨fun _ h => h,fun _ h => h.1.2.1⟩

theorem count_cells (hm : IU822Internal.fairCoin μ) (n : N M)
    (sub : M.sub X (words n)) : BorelSet (cells n X) (bits M) M.omega ∧
      ∃ j : N M, ∃ f, inj M j.v X f ∧ ¬ PositiveAt μ (cells n X) j.v (pow n).v := by
  have law := as_probability (graph_cantor M) hm.1
  obtain ⟨s,hs,_,_,empty,_⟩ := law
  rw [← hs]
  apply word_ind n (p:=fun W => M.mem (cells n W) s ∧
    ∃ j : N M, ∃ f, inj M j.v W f ∧ ¬ PositiveAt μ (cells n W) j.v (pow n).v) X sub
  · intro Γ A L v
    have a := cellsV (Num.const n) v
    apply D.and (a.mem (V.const s))
    apply D.exN
    apply D.ex
    have b := (Num.norm (V.last A)).up
    exact (injD b.v v.up.up (V.last _)).and (posD a.up.up b μ (pow n).v).neg
  · rw [cells_empty]
    refine ⟨(hs _).mpr (empty_borel M),0,M.empty,⟨fun _ h => (M.empty_spec _ h).elim,
      fun _ _ h => (M.empty_spec _ h).elim⟩,?_⟩
    rintro ⟨r,g,p⟩
    obtain ⟨q,_,hq⟩ := p
    exact empty _ _ M.empty_spec g q hq
  · rintro W w _ hw out ⟨old,j,f,hf,bound⟩
    obtain ⟨g,hg⟩ := grow hf out
    have ha := (hs _).mp old
    obtain ⟨hb,small⟩ := single_mass hm ((in_words n w).mp (sub _ hw))
    obtain ⟨dis,join⟩ := attach_cell n out
    exact ⟨(hs _).mpr (BorelSet.join join ha hb),S j,g,hg,
      add_cell_bound (as_probability (graph_cantor M) hm.1) ha hb dis join bound small⟩

def stage (O : M.obj) (n : N M) := cells n (level O n)

theorem stage_bound (hm : IU822Internal.fairCoin μ) (e : budget M O k) (m : N M) :
    BorelSet (stage O (plus k m)) (bits M) M.omega ∧
    ¬ PositiveAt μ (stage O (plus k m)) (1 : N M).v (pow k).v := by
  have sub : M.sub (level O (plus k m)) (words (plus k m)) :=
    fun w t => (in_words _ _).mpr ((level_mem _ _ _).mp t).1
  obtain ⟨a,j,f,h,b⟩ := count_cells hm (plus k m) sub
  exact ⟨a,dyadic (as_probability (graph_cantor M) hm.1) (index_bound h e) b⟩

end IU891.Timed.Budget
