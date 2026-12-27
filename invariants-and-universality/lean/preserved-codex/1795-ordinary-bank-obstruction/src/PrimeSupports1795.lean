import SparseGraphs1795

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

variable {W U₀ a b d f v w : S.{u}} {F : Type} [Fintype F] [AddCommGroup F] [One F]

def CodeSpace (V W : S.{u}) (N : Clock O) (F : Type) [Fintype F] [AddCommGroup F]
    [One F] (U₀ E P A D I : S.{u}) :=
  U₀ ∈ V ∧ (∀ x, x ∈ U₀ ↔ x ∈ V ∧ Vector V W N F x) ∧
  N.tick 0 ∈ U₀ ∧ (∀ x, Value N (N.tick 0) x (0 : F)) ∧
  E ∈ V ∧ Injection W U₀ E ∧
  (∀ x ∈ W, ∀ v ∈ U₀, pairSet x v ∈ E ↔ Spike (token N (1 : F)) x v) ∧
  P ∈ V ∧ rectangle U₀ U₀ P ∧
  A ∈ V ∧ Graph P U₀ A (BinaryOn N W U₀ (fun x y : F => x + y)) ∧
  D ∈ V ∧ Graph P U₀ D (BinaryOn N W U₀ (fun x y : F => x - y)) ∧
  I ∈ V ∧ Graph U₀ U₀ I (fun x y => pairSet (pairSet (N.tick 0) x) y ∈ D)

theorem codeSpace (F : Type) [Fintype F] [AddCommGroup F] [One F] (ne : (0 : F) ≠ 1)
    (N : Clock O) (c : Frame V m) (ho : O ∈ V)
    (down : ∀ n ∈ O, Normalize.sub n O) (hw : W ∈ V) :
    ∃ U₀ E P A D I, CodeSpace V W N F U₀ E P A D I := by
  have hy := c.down ho (N.mem (Fintype.card F))
  obtain ⟨U₀,hu,h,E,he,inj,sp⟩ := storage N c ho down hw _ hy _ (tokenIn N (0 : F))
    _ (tokenIn N (1 : F)) (fun u => ne (tokenInj u))
  have z := c.down ho (N.mem 0)
  have empty (x) (e : x ∈ N.tick 0) : False := by
    obtain ⟨i,_⟩ := (ticks down (.refl _)).mp e
    exact Fin.elim0 i
  have no (s : S.{u}) : SetFunction (N.tick 0) s (N.tick 0) :=
    ⟨fun x hx => (empty x hx).elim,fun x hx => (empty x hx).elim⟩
  have hz : N.tick 0 ∈ U₀ := (h _).mpr ⟨z,_,z,fun x hx => (empty x hx).elim,
    ⟨_,N.mem 0,_,z,no _,fun x hx => (empty x hx).elim⟩,no _,fun x hx => (empty x hx).elim⟩
  obtain ⟨P,hp,sq⟩ := c.prod hu hu
  obtain ⟨A,ha,add⟩ := binaryGraph c ho hw down hu h hp sq (fun x y : F => x + y) (add_zero _)
  obtain ⟨D,hd,diff⟩ := binaryGraph c ho hw down hu h hp sq (fun x y : F => x - y) (sub_self _)
  have rel : Relation c (fun x y => pairSet (pairSet (N.tick 0) x) y ∈ D) :=
    fun x y => (con c hd).edge ((con c z).pair x) y
  obtain ⟨I,hi,inv⟩ := rel.graph hu hu (fun _ hx => diff.1.2 _ ((prodPair sq).mpr ⟨hz,hx⟩))
  exact ⟨U₀,E,P,A,D,I,hu,h,hz,fun _ => .inl ⟨rfl,fun _ _ => empty _⟩,
    he,inj,sp,hp,sq,ha,add,hd,diff,hi,inv⟩

def PrimeSpaces (V O : S.{u}) :=
  ∀ N : Clock O, ∀ W ∈ V, ∀ q : ℕ, ∀ hq : q.Prime,
    letI : NeZero q := ⟨hq.ne_zero⟩
    ∃ U₀ E P A D I, CodeSpace V W N (ZMod q) U₀ E P A D I

theorem primeSpaces (c : Frame V m) (ho : O ∈ V)
    (down : ∀ n ∈ O, Normalize.sub n O) : PrimeSpaces V O := by
  intro N W hw q hq
  have : Fact (1 < q) := ⟨hq.one_lt⟩
  exact codeSpace (ZMod q) zero_ne_one N c ho down hw

end IU1795.Ordinary.Transport
end
