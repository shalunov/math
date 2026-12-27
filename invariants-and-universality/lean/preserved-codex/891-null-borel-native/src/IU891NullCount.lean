import IU891NullSum
import IU891BudgetLevel

/-! Store the bijection in the ranking direction. Its inverse is the
    enumeration. The graph has exactly the current family as domain. -/
open IU823FO IU881 Classical
open IU881.Freeze IU881.Shift
open IU862.Native.Bridge (bits bits_spec encode encode_binary encode_decode
  decode_encode binary_iff vDecode native_zf)
open IU.SmallTests (MapTo Get BorelSet Borels PositiveAt NullBorel)
open IU821FO (pow pow_pos stretch)
open IU891.Timed.Budget
noncomputable section
namespace IU891.Timed.NullTransfer
universe u
attribute [local instance] IU891.Timed.structureOf
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 5500
variable {M : Model.{u}} {X Y O U a b c d f g s t r w x y μ : M.obj}
variable {n i j k l m : N M} {z : Real M}
variable {Γ : Type u} {A : Ctx M Γ} {L Q R : Γ → M.obj} {p q : Γ → N M}
open IU862.Native.Arithmetic (numTimes)

def Ranks (X : M.obj) (j : N M) (f : M.obj) :=
  Maps M X j.v f ∧
  (∀ x y, M.mem x X → M.mem y X → read M f x = read M f y → x = y) ∧
  ∀ i, M.mem i j.v → ∃ x, M.mem x X ∧ read M f x = i

theorem ranksD (a : V A L) (b : Num A p) (c : V A Q) :
    D A (fun t => Ranks (L t) (p t) (Q t)) := by
  unfold Ranks Maps
  sets881

theorem rank_empty (M : Model.{u}) : Ranks M.empty (0 : N M) M.empty := by
  refine ⟨⟨fun t => ?_,fun x h => (M.empty_spec x h).elim⟩,
    fun x _ h => (M.empty_spec x h).elim,fun i h => (M.empty_spec i h).elim⟩
  exact iff_of_false (M.empty_spec t) fun ⟨x,h,_⟩ => M.empty_spec x h

theorem rank_grow (hf : Ranks X j f) (out : ¬ M.mem w X) :
    ∃ g, Ranks (tag M X w) (S j) g := by
  let v := fun x => if x = w then j.v else read M f x
  have dv : V (base M) v := by unfold v; apply V.ite <;> fo
  let g := graphOn M (tag M X w) v
  have old (x : M.obj) (h : M.mem x X) : read M g x = read M f x := by
    unfold g
    rw [rd_graph dv (tag_mem.mpr (.inl h))]
    exact ite_eq_right (fun (e : x = w) => out (e ▸ h))
  have last : read M g w = j.v := by
    unfold g
    rw [rd_graph dv (tag_mem.mpr (.inr rfl))]
    exact ite_eq_left rfl
  have ne (x : M.obj) (a : M.mem x X) : read M f x ≠ j.v :=
    fun e => ir j (show M.mem j.v j.v from e ▸ hf.1.2 _ a)
  refine ⟨g,maps_graph dv ?_,fun x y hx hy e => ?_,fun i hi => ?_⟩
  · intro x hx
    change M.mem (v x) (tag M j.v j.v)
    apply tag_mem.mpr
    unfold v
    split
    · exact .inr rfl
    next h => exact .inl (hf.1.2 _ ((tag_mem.mp hx).resolve_right h))
  · rcases tag_mem.mp hx with a|rfl <;> rcases tag_mem.mp hy with b|rfl
    · exact hf.2.1 x y a b ((old _ a).symm.trans (e.trans (old _ b)))
    · exact (ne _ a ((old _ a).symm.trans (e.trans last))).elim
    · exact (ne _ b ((old _ b).symm.trans (e.symm.trans last))).elim
    · rfl
  · change M.mem i (tag M j.v j.v) at hi
    rcases tag_mem.mp hi with a|rfl
    · obtain ⟨x,hx,t⟩ := hf.2.2 i a
      exact ⟨x,tag_mem.mpr (.inl hx),(old x hx).trans t⟩
    · exact ⟨w,tag_mem.mpr (.inr rfl),last⟩

theorem exactD (a : V A L) (b : Num A p) (μ : M.obj) (n : N M) :
    D A (fun t => ExactMass μ (L t) (p t) n) := by
  unfold ExactMass
  apply D.allN
  apply D.allN
  have i := (Num.norm (V.last A)).up
  have l := Num.norm (V.last A.up)
  apply D.imp ((Num.const 0).lt l)
  apply D.iff _ ((numTimes i (Num.const (pow n))).lt (numTimes b.up.up l))
  simp only [PositiveAt,get_iff]
  apply D.ex
  exact ((a.up.up.up.ord (V.last _)).mem (V.const μ)).and
    ((i.up.v.ord l.up.v).mem (V.last _))

theorem exact_count (ad : AD M) (hm : IU822Internal.fairCoin μ) (n : N M)
    (sub : M.sub X (words n)) : BorelSet (cells n X) (bits M) M.omega ∧
      ∃ j : N M, ∃ f, Ranks X j f ∧ ExactMass μ (cells n X) j n := by
  obtain ⟨s,hs,_⟩ := as_probability (graph_cantor M) hm.1
  rw [← hs]
  apply word_ind n (p:=fun W => M.mem (cells n W) s ∧
    ∃ j : N M, ∃ f, Ranks W j f ∧ ExactMass μ (cells n W) j n) X sub
  · intro Γ A L v
    have a := cellsV (Num.const n) v
    apply D.and (a.mem (V.const s))
    apply D.exN
    apply D.ex
    have j := (Num.norm (V.last A)).up
    exact (ranksD v.up.up j (V.last _)).and (exactD a.up.up j μ n)
  · rw [cells_empty]
    exact ⟨(hs _).mpr (empty_borel M),0,M.empty,rank_empty M,exact_empty hm n⟩
  · rintro W w _ hw out ⟨old,j,f,hf,px⟩
    obtain ⟨g,hg⟩ := rank_grow hf out
    have a := (hs _).mp old
    obtain ⟨b,qy⟩ := exact_cell ad hm ((in_words n w).mp (sub _ hw))
    obtain ⟨dis,join⟩ := attach_cell n out
    exact ⟨(hs _).mpr (BorelSet.join join a b),S j,g,hg,exact_insert ad hm a b dis join px qy⟩

end IU891.Timed.NullTransfer
