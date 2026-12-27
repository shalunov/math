import IU882CoinWeights
open IU823FO IU16410 IU882 IU821FO Classical
noncomputable section
namespace IU882.Coin
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5500000
set_option maxRecDepth 7000
variable {Γ : Type u} {A : Ctx M Γ} {a b c d : Γ → N M} {r t : Γ → Real M}
variable {P T : Real M → Prop} {B x y z : Real M} {j k m n w : N M}
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
local infixl:70 " *ₘ " => times
variable {μ : M.obj}

theorem event_open (d : Region M P) (o : Overt P) : M.mem (event P) (ActualBorel M) :=
  actualBorel_open ⟨event_sub d,by intro x; simp only [event_at d]; exact o x⟩
theorem event_complement (d : Region M P) :
    event (fun x => ¬P x) = ClopenDiff M (C M) (event P) := by
  apply M.ext; intro x
  rw [event_spec (P:=fun x => ¬P x) (fun v => (d v).neg),clopenDiff_spec,event_spec d]
  exact ⟨fun h => ⟨h.1,fun a => h.2 a.2⟩,fun h => ⟨h.1,fun a => h.2 ⟨h.1,a⟩⟩⟩

def initial (P : Real M → Prop) (n i : N M) (x : Real M) := P x ∧ Cyl x n < i
theorem initDef (d : Region M P) (n : N M) : ChoiceDef M (initial P n) :=
  fun i x => (d x).and ((cylD x (Num.const _)).lt i)
theorem initR (d : Region M P) (n i : N M) : Region M (initial P n i) :=
  fun x => initDef d n (Num.const i) x
theorem initL (p : IU821FO.Local n P) (i : N M) : IU821FO.Local n (initial P n i) :=
  fun x y e h => ⟨p x y e h.1,by rw [← cyl_eq e]; exact h.2⟩
theorem initSize (d : Region M P) (n : N M) (i : Num A a) :
    Num A (fun t => size (initial P n (a t)) n) := by
  apply countD (P:=fun t => slice (initial P n (a t)) n)
  apply D.exR
  let y := RV.view (V.last A.up)
  exact ((Num.norm (V.last A)).up.eq (cylD y (Num.const _))).and (initDef d n i.up.up y)

theorem init_card (d : Region M P) (x : Real M) (h : P x) :
    size (initial P n (S (Cyl x n))) n = S (size (initial P n (Cyl x n)) n) := by
  apply Card.value
  apply (size_card (initR d _ _) _).insert (x:=Cyl x n)
  · rintro ⟨y,e,_,t⟩
    exact ir _ (e ▸ t : Cyl x n < Cyl x n)
  intro w
  constructor
  · rintro ⟨y,rfl,k,l⟩
    exact (ltS.mp l).elim Or.inr (fun e => .inl ⟨y,rfl,k,e⟩)
  · rintro (⟨y,rfl,k,l⟩|rfl)
    · exact ⟨y,rfl,k,ltS.mpr (.inr l)⟩
    exact ⟨x,rfl,h,next _⟩

theorem init_add (l : NativeFair M μ) (d : Region M P) (p : IU821FO.Local n P)
    (x : Real M) (h : P x) :
    read M μ (event (initial P n (S (Cyl x n)))) =
      CutAdd M (read M μ (event (initial P n (Cyl x n)))) (weight 1 n) := by
  let E := event (initial P n (Cyl x n))
  have union : event (initial P n (S (Cyl x n))) = TapeUnion M E (TapeCylinder M n x) := by
    apply M.ext; intro z
    unfold E
    rw [event_spec (initR d _ _),tapeUnion_spec,event_spec (initR d _ _),tapeCylinder_spec]
    constructor
    · rintro ⟨a,b,t⟩
      exact (ltS.mp t).elim (fun e => .inr ⟨a,agreeCyl (by rw [← e]; exact own _ _)⟩)
        (fun e => .inl ⟨a,b,e⟩)
    · rintro (⟨a,b,t⟩|⟨a,t⟩)
      · exact ⟨a,b,ltS.mpr (.inr t)⟩
      exact ⟨a,p _ _ t h,ltS.mpr (.inl (cyl_eq t).symm)⟩
  rw [union,← fair_weight l n x]
  apply probability_add_two l.1 (event_open (initR d _ _) (initL p _).overt)
    (native_borel_cylinder _ _)
  rintro z ⟨u,v⟩
  have e := ((event_spec (initR d _ _) z).mp u).2.2
  rw [cyl_eq ((tapeCylinder_spec _ _ z).mp v).2] at e
  exact ir _ e

/-- Exact native cut on a clopen event, via internal enumeration of
its distinct prefix words, including every nonstandard level. -/
theorem clopen_mass (l : NativeFair M μ) (d : Region M P) (p : IU821FO.Local n P) :
    read M μ (event P) = weight (size P n) n := by
  have f (i) : read M μ (event (initial P n i)) = weight (size (initial P n i) n) n := by
    apply D.ind (r:=fun i => read M μ (event (initial P n i)) =
      weight (size (initial P n i) n) n) _ _ _ i
    · let a := Num.norm (V.root M)
      exact ((V.const μ).rd (eventD (initDef d n) a)).eq (weightD n (initSize d n a))
    · have z : event (initial P n 0) = M.empty := M.ext _ _ fun x =>
        iff_of_false (fun h => lt0 _ (((event_spec (initR d _ _) _).mp h).2.2)) (M.empty_spec _)
      have c := (Card.zero (P:=slice (initial P n 0) n)
        (fun _ ⟨_,_,_,h⟩ => lt0 _ h)).value
      rw [z,l.1.2.1,size,c,weight_zero]
    · intro i ih
      by_cases a : slice P n i
      · obtain ⟨x,rfl,h⟩ := a
        rw [init_card d x h,init_add l d p x h,ih,weight_succ]
      have e : initial P n (S i) = initial P n i := funext fun x => propext
        ⟨fun b => ⟨b.1,(ltS.mp b.2).resolve_left fun t => a ⟨x,t.symm,b.1⟩⟩,
         fun b => ⟨b.1,ltS.mpr (.inr b.2)⟩⟩
      rwa [e]
  obtain ⟨i,g⟩ := (level_count n).bounded
  have e : initial P n i = P := funext fun x =>
    propext ⟨And.left,fun h => ⟨h,g _ ⟨x,rfl⟩⟩⟩
  have t := f i
  rwa [e] at t
end IU882.Coin
