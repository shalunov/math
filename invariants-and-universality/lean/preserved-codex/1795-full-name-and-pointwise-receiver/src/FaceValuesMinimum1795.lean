import ArrayValues1795

/-! The same two full name tests compute the attained ordinary minimum.
Both directions use identical axes, tag maps and finite arity. -/
noncomputable section
namespace IU1795.Full
open Cardinal EastonBV EastonBV.Name EastonBV.SetFormula IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Full
universe u
variable {Ω X Y Z I : Type u} {κ θ q : Cardinal.{u}} {w : Ω}
open InvariantsUniversality.MissingColors
variable {B : Type u} [CompleteBooleanAlgebra B] [Nontrivial I] (X : I → Type u)

def minimumValue (κ q : Cardinal.{u}) (B : Type u) [CompleteBooleanAlgebra B] : B :=
  arrays X κ (ord B q) ⊓ avoid X κ (ord B q)

theorem minimumAt (w : Ω) (q : Cardinal.{u}) (e : Color κ ≃ Bits.{u}) :
    w ∈ minimumValue X κ q (Set Ω) ↔ ExactDecoderNumber (k := κ) (dropFace X) q := by
  rw [minimumValue,meetAt,arraysAt X (colors w q),avoidAt]
  constructor
  · rintro ⟨⟨d,hd⟩,h⟩
    refine ⟨⟨Color q,fun i t => e.symm (d i t),mk_ord_toType _,?_⟩,?_⟩
    · intro a
      obtain ⟨i,f,hf⟩ := hd (e ∘ a)
      exact ⟨i,reads_iff.mp ⟨f,fun x => e.symm_apply_eq.mpr (hf x)⟩⟩
    · intro L D hd'
      apply le_of_not_gt
      intro hl
      obtain ⟨a,ha⟩ := h L hl (fun i t => e (D i t))
      obtain ⟨i,hi⟩ := hd' (e.symm ∘ a)
      obtain ⟨f,hf⟩ := reads_iff.mpr hi
      exact ha i ⟨f,fun x => e.eq_symm_apply.mp (hf x)⟩
  · intro h
    refine ⟨?_,fun _ hj D => omitted_table h e D hj⟩
    obtain ⟨L,d,hl,hd⟩ := h.1
    obtain ⟨b⟩ : Nonempty (Color q ≃ L) := Cardinal.eq.mp ((mk_ord_toType _).trans hl.symm)
    refine ⟨fun i t => e (d (b i) t),fun a => ?_⟩
    obtain ⟨i,hi⟩ := hd (e.symm ∘ a)
    obtain ⟨f,hf⟩ := reads_iff.mpr hi
    obtain ⟨j,rfl⟩ := b.surjective i
    exact ⟨j,f,fun x => e.eq_symm_apply.mp (hf x)⟩

theorem minimumOfNames (h : OnAxes B κ θ X) :
    continuum B κ ≤ minimumValue X κ (2 ^ κ) B :=
  le_inf (h.exact.trans (inf_le_left.trans inf_le_left)) (avoidOfNames X h)

variable {X}
def arityValue (κ q : Cardinal.{u}) (T : Name B) (n : ℕ) : B :=
  ⨆ (S : Type u) (_ : Fintype S) (_ : Nontrivial S) (A : S → Type u)
      (_ : Fintype.card S = n),
    (⨅ i, Power.onto (checkedCarrier B (A i)) T) ⊓ minimumValue A κ q B

def allValues (κ q : Cardinal.{u}) (T : Name B) : B :=
  ⨅ n : ℕ, ⨅ _ : 2 ≤ n, arityValue κ q T n

theorem valuesOfNames (h : AllNames B κ θ) :
    continuum B κ ≤ allValues κ (2 ^ κ) (ord B θ) := by
  refine le_iInf fun n => le_iInf fun hn => ?_
  obtain ⟨S,fi,nt,A,hn',ha⟩ := h.2.2 n hn
  unfold arityValue
  refine le_iSup_of_le S (le_iSup_of_le fi (le_iSup_of_le nt
    (le_iSup_of_le A (le_iSup_of_le hn' (le_inf ?_ (minimumOfNames A ha))))))
  exact le_iInf fun i => le_top.trans (ha.sizes.axes i).ge

theorem valuesAt {T : Obj Ω} {U : Type u} (t : Code w T U) (eq : κ = 𝔠) :
    w ∈ allValues κ (2 ^ κ) T ↔ IU179.FaceNumbers κ (#U) := by
  obtain ⟨e⟩ : Nonempty (Color κ ≃ Bits.{u}) :=
    Cardinal.eq.mp ((mk_ord_toType _).trans (eq.trans bitsCard.symm))
  simp only [allValues,arityValue,infAt,supAt,meetAt]
  constructor
  · intro h n hn
    obtain ⟨S,fi,nt,A,card,hs,hm⟩ := h n hn
    exact ⟨S,A,(mk_fintype _).trans (congrArg Nat.cast card),
      fun i => (ontoAt (codes w (A i)) t).mp (hs i),(minimumAt A w _ e).mp hm⟩
  · intro h n hn
    obtain ⟨S,A,card,hs,hm⟩ := h n hn
    obtain ⟨fi,nt⟩ := IU179.faceInstances hn card
    let fi := Fintype.ofFinite S
    exact ⟨S,fi,nt,A,Nat.cast_injective (R := Cardinal.{u}) ((mk_fintype S).symm.trans card),
      fun i => (ontoAt (codes w (A i)) t).mpr (hs i),(minimumAt A w _ e).mpr hm⟩

end IU1795.Full
