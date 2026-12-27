import OrdinalDecoder1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}

variable {a t h j s l w : S.{u}} {k : ℕ}

def SameLabels (a t : S.{u}) (P Q : Fin k → S.{u}) :=
  ∀ i b, pairSet (P i) b ∈ a ↔ pairSet (Q i) b ∈ t

variable {P Q : Fin k → S.{u}}

theorem sameSlot (eq : SameLabels a t P Q) (i : Fin k) {b : S.{u}} :
    H.atSlot C h j s l a (P i) w b ↔ H.atSlot C h j s l t (Q i) w b := by
  simp only [Hosts.atSlot,eq i]

theorem sameWord (eq : SameLabels a t P Q) (L : List (Fin k)) (b : S.{u}) :
    H.word C h j s l a w (L.map P) b ↔ H.word C h j s l t w (L.map Q) b := by
  induction L generalizing b with
  | nil => exact Iff.rfl
  | cons i L ih =>
    simp only [List.map_cons,Hosts.word,sameSlot eq,ih]

theorem sameCompatible (eq : SameLabels a t P Q) :
    H.compatibleAt C (List.ofFn P) h j s l a ↔
      H.compatibleAt C (List.ofFn Q) h j s l t := by
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_,?_⟩
  · intro r i hi w hw
    obtain ⟨z,rfl⟩ := List.mem_ofFn.mp hi
    obtain ⟨_,u,v⟩ := r _ (List.mem_ofFn.mpr ⟨z,rfl⟩) w hw
    exact ⟨_,u,(sameSlot eq z).mp v⟩
  intro r i hi w hw
  obtain ⟨z,rfl⟩ := List.mem_ofFn.mp hi
  obtain ⟨_,u,v⟩ := r _ (List.mem_ofFn.mpr ⟨z,rfl⟩) w hw
  exact ⟨_,u,(sameSlot eq z).mpr v⟩

theorem sameRead (eq : SameLabels a t P Q) :
    H.read C (List.ofFn P) h a w ↔ H.read C (List.ofFn Q) h t w := by
  have u (j s l b) : H.word C h j s l a w (List.ofFn P) b ↔
      H.word C h j s l t w (List.ofFn Q) b := by
    simpa only [List.map_ofFn,Function.comp_id] using
      (sameWord (H := H) (C := C) (h := h) (j := j) (s := s) (l := l) (w := w)
        eq (List.ofFn id) b)
  simp only [Hosts.read,sameCompatible eq,u]

variable {I : Type u} [Nontrivial I] {X : I → Type u} {v : View M X κ}
  {n ord W r Z f b : S.{u}} {p : Fin k ≃ I}

omit [Nontrivial I] in
theorem acrossOutput (c : Frame V m) (down : ∀ n ∈ O, Normalize.sub n O)
    (e : n.Equiv (N.tick k)) (hh : h ∈ V)
    (ag : BankAgreement H C N (orderKeys M p) n (axisSet M I) ord J v.args v.rules W r Z f)
    (ht : t ∈ v.args) (ha : a ∈ Z) (edge : pairSet t a ∈ f) :
    Output H C N n h a b ↔ H.output C (orderKeys M p) h t b := by
  have u := c.down ag.args.targetIn ha
  rw [ordinalOutput c down e hh u ((ag.args.targetSpec _ u).mp ha)]
  have eq : SameLabels a t (fun i : Fin k => N.tick i.val) (fun i => key M (p i)) :=
    fun i y => (ag.labels _ ht _ ha edge _ _ (ag.positions.atKey i) y).symm
  exact ⟨fun q w hw => (q w hw).trans (sameRead eq),
    fun q w hw => (q w hw).trans (sameRead eq).symm⟩

end IU1795.Ordinary.Transport
end
