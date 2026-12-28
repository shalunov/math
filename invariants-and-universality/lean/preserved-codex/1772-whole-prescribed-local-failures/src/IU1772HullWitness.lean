import IU1772HullSatisfaction
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Hulls
open IUActualGroundForcing ZFSet Thin Spines
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}


def Input (v : Nat → ZFSet.{u}) (i : ZFSet.{u}) : Assignment.{u} :=
  fun k x => pair i x ∈ v k
def Search (U : ZFSet.{u}) (φ : Sentence) (v : Nat → ZFSet.{u}) (i x : ZFSet.{u}) :=
  Truth U (push (fun y => y = x) (Input v i)) φ

theorem search_mem (W : Space N) (im : I ∈ N) (um : U ∈ N) (φ : Sentence)
    {v : Nat → ZFSet.{u}} (m : Params N v) : pairSep (Search U φ v) I U ∈ N := by
  have p := Params.cons m um
  refine relation W im um p _ (satisfaction W φ (parameter p 0).up.up
    (v := fun w => push (fun y => y = w.1) (Input v w.2.1)) ?_)
  rintro (_|k)
  · exact .var Slot.new
  exact .graph Slot.new.up (parameter p (k+1)).up.up

theorem search_iff (φ : Sentence) {v w : Nat → ZFSet.{u}}
    (h : ∀ k, IsFunc I U (v k)) (l : i ∈ I) (r : ∀ k, pair i (w k) ∈ v k) (xu : x ∈ U) :
    Search U φ v i x ↔ Holds U (push x w) φ := by
  have m : Params U w := fun k => (pair_mem_prod.mp ((h k).1 (r k))).2
  apply truth_iff φ _ _ (Params.cons m xu)
  rintro (_|k)
  · exact fun _ _ => Iff.rfl
  exact fun y _ => ⟨fun a => ((h k).2 _ l).unique a (r k),fun e => e.symm ▸ r k⟩

def Witnesses (N U : ZFSet.{u}) :=
  ∀ I ∈ N, ∀ v : Nat → ZFSet.{u}, Params N v → (∀ k, IsFunc I U (v k)) →
    ∀ φ : Sentence, ∃ R ∈ N, ∃ F ∈ N, R ⊆ prod I U ∧ F ⊆ R ∧ Single F ∧
      ∀ i ∈ I, ∀ w : Nat → ZFSet.{u}, (∀ k, pair i (w k) ∈ v k) →
        (∀ x ∈ U, pair i x ∈ R ↔ Holds U (push x w) φ) ∧
        (Holds U w (.ex φ) ↔ ∃ x ∈ U, pair i x ∈ F)

theorem witnesses (W : Space N) (idx : Indexed N U) : Witnesses N U := by
  intro I im v m h φ
  have rm := search_mem W im idx.1 φ m
  obtain ⟨F,fm,u,s,b⟩ := choose_relation W im idx rm
  refine ⟨_,rm,_,inter_mem W fm rm,rel_sub,fun _ k => (mem_inter.mp k).2,
    fun _ _ _ a b => u _ _ _ (mem_inter.mp a).1 (mem_inter.mp b).1,?_⟩
  intro i hi w r
  have rd (x) (xu : x ∈ U) : pair i x ∈ pairSep (Search U φ v) I U ↔ Holds U (push x w) φ :=
    rel_pair.trans ((and_iff_right hi).trans ((and_iff_right xu).trans (search_iff φ h hi r xu)))
  refine ⟨rd,?_⟩
  constructor
  · rintro ⟨x,k,p⟩
    obtain ⟨y,l,q⟩ := b _ hi _ k ((rd _ k).mpr p)
    exact ⟨y,l,mem_inter.mpr ⟨q,s _ _ q⟩⟩
  exact fun ⟨x,k,p⟩ => ⟨_,k,(rd _ k).mp (mem_inter.mp p).2⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Hulls
end
