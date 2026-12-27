import IUOrdinarySets1794

/-! Closure under ordinary separation. Only the filter laws on owned
functions are used. No completeness of the generic ultrafilter is needed. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V : SetObj.{u}}

abbrev S := SetObj.{u}
abbrev Env (B : Type u) [CompleteBooleanAlgebra B] := List (Name B)
abbrev Val (B : Type u) [CompleteBooleanAlgebra B] := Env B → Name B
abbrev Test (B : Type u) [CompleteBooleanAlgebra B] := Env B → B

def select (a : Name B) (f : Test B) :=
  cut a (fun z => ⨆ x : Name B, beq z x ⊓ f [x])

theorem selected (a : Name B) (f : Test B) (z : Name B) :
    Truth (mem z (select a f)) (fun M G => In G z a ∧
      ∃ x : Name B, Own M x ∧ Same G z x ∧ G.holds (f [x])) := by
  have h (y w : Name B) : beq y w ⊓ (⨆ x, beq y x ⊓ f [x]) ≤ ⨆ x, beq w x ⊓ f [x] := by
    rw [inf_iSup_eq]
    exact iSup_le fun x => le_iSup_of_le x (le_inf
      ((le_inf (inf_le_left.trans_eq (beq_symm _ _))
        (inf_le_right.trans inf_le_left)).trans (beq_trans _ _ _))
      (inf_le_right.trans inf_le_right))
  rw [select,mem_cut _ _ h]
  exact (Truth.atom _).and (Truth.some fun _ => (Truth.atom _).and (Truth.atom _))

def hd (l : Env B) : Name B := l.headD empty

structure ClosedOps (M : Hull.{u}) (B : Type u) [CompleteBooleanAlgebra B] : Prop where
  nil : Own M ([] : Env B)
  cons : ∀ a : Name B, Own M a → ∀ l : Env B, Own M l → Own M (a :: l)
  head : Own M (hd (B := B))
  wk : ∀ f : Val B, Own M f → Own M (fun l : Env B => f l.tail)
  con : ∀ a : Name B, Own M a → Own M (fun _ : Env B => a)
  pair : ∀ f : Val B, Own M f → ∀ g : Val B, Own M g → Own M (fun l => Name.pair (f l) (g l))
  mem : ∀ f : Val B, Own M f → ∀ g : Val B, Own M g → Own M (fun l => Name.mem (f l) (g l))
  eq : ∀ f : Val B, Own M f → ∀ g : Val B, Own M g → Own M (fun l => beq (f l) (g l))
  both : ∀ f : Test B, Own M f → ∀ g : Test B, Own M g → Own M (fun l => f l ⊓ g l)
  neg : ∀ f : Test B, Own M f → Own M (fun l => (f l)ᶜ) ∧
    ∀ l : Env B, Own M l → ∀ G : Generic M B, G.holds (f l)ᶜ ↔ ¬ G.holds (f l)
  ex : ∀ f : Test B, Own M f → Own M (fun l => ⨆ x, f (x :: l)) ∧
    ∀ l : Env B, Own M l → ∀ G : Generic M B, G.holds (⨆ x, f (x :: l)) ↔
      ∃ x, Own M x ∧ G.holds (f (x :: l))
  cut : ∀ a : Name B, Own M a → ∀ f : Test B, Own M f → Own M (select a f) ∧
    ∀ z, Own M z → ∀ G : Generic M B, In G z (select a f) ↔
      In G z a ∧ ∃ x, Own M x ∧ Same G z x ∧ G.holds (f [x])

theorem closedOps : ∀ᶠ M in club, ClosedOps M B := by
  filter_upwards [own ([] : Env B), diagonal fun a : Name B => diagonal fun l : Env B => own (a :: l),
    own (hd (B := B)), diagonal fun f : Val B => own (fun l : Env B => f l.tail),
    diagonal fun a : Name B => own (fun _ : Env B => a),
    diagonal fun f : Val B => diagonal fun g : Val B => own (fun l => Name.pair (f l) (g l)),
    diagonal fun f : Val B => diagonal fun g : Val B => own (fun l => Name.mem (f l) (g l)),
    diagonal fun f : Val B => diagonal fun g : Val B => own (fun l => beq (f l) (g l)),
    diagonal fun f : Test B => diagonal fun g : Test B => own (fun l => f l ⊓ g l),
    diagonal fun f : Test B => (own (fun l => (f l)ᶜ)).and
      (diagonal fun l => (Truth.atom (f l)).neg),
    diagonal fun f : Test B => (own (fun l => ⨆ x, f (x :: l))).and
      (diagonal fun l => Truth.some fun x => Truth.atom (f (x :: l))),
    diagonal fun a : Name B => diagonal fun f : Test B => (own (select a f)).and
      (diagonal fun z => selected a f z)] with M a b c d e f g h i j k l
  exact ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩

structure Frame (V : S.{u}) (m : Interpretation G κ θ) : Prop where
  same : V.Equiv m.U
  ops : ClosedOps M B

variable {m : Interpretation G κ θ}
theorem Frame.down (c : Frame V m) {a b : S.{u}} (ha : a ∈ V) (hb : b ∈ a) : b ∈ V :=
  (PSet.Mem.congr_right c.same).mpr
    (transitive _ ((PSet.Mem.congr_right c.same).mp ha) hb)

theorem Frame.name (c : Frame V m) {a : S.{u}} (ha : a ∈ V) : ∃ x, Full.Ref m x a :=
  Full.represented m ((PSet.Mem.congr_right c.same).mp ha)

theorem Frame.inside (c : Frame V m) {a : S.{u}} {x : Name B} (hx : Full.Ref m x a) : a ∈ V :=
  (PSet.Mem.congr_right c.same).mpr (Full.inside m hx)

theorem eqRef {a b : S.{u}} {x y : Name B} (hx : Full.Ref m x a) (hy : Full.Ref m y b) :
    Same G x y ↔ a.Equiv b := by
  obtain ⟨u,e⟩ := hx
  obtain ⟨v,f⟩ := hy
  rw [← value_eq (hx := u) (hy := v),← collapse_eq m.model.founded m.model.ext]
  exact ⟨fun h => (e.trans h).trans f.symm,fun h => (e.symm.trans h).trans f⟩

theorem pairRef {a b : S.{u}} {x y : Name B} (hx : Full.Ref m x a) (hy : Full.Ref m y b) :
    Full.Ref m (pair x y) (pairSet a b) := by
  obtain ⟨u,e⟩ := hx
  obtain ⟨v,f⟩ := hy
  exact ⟨m.laws.pairs _ u _ v,(pairSet_congr e f).trans
    (collapse_pair m.model.founded m.kur _ _).symm⟩

end IU1795.Ordinary
end
