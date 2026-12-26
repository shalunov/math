import IU633Internal
import IU823Codes

open IU16410 IU823FO
noncomputable section
namespace IU633FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}

theorem termDef (t : IU633.T M.obj) {s : Γ → Nat → M.obj}
    (h : ∀ i, V A (fun x => s x i)) :
    V A (fun x => IU633.val M.ordered (s x) t) := by
  induction t with
  | c a => exact V.const a
  | v i => exact h i
  | p _ _ l r => exact l.ord r

theorem formDef (p : IU633.F M.obj) {s : Γ → Nat → M.obj}
    (h : ∀ i, V A (fun x => s x i)) :
    D A (fun x => IU633.sat M.mem M.ordered (s x) p) := by
  induction p generalizing Γ with
  | mem a b => exact (termDef a h).mem (termDef b h)
  | eq a b => exact (termDef a h).eq (termDef b h)
  | conj _ _ l r => exact (l h).and (r h)
  | disj _ _ l r => exact (l h).or (r h)
  | iff _ _ l r => exact (l h).iff (r h)
  | imp _ _ l r => exact (l h).imp (r h)
  | neg _ l => exact (l h).neg
  | ex a l =>
    rw [show (fun x => IU633.sat M.mem M.ordered (s x) (.ex a)) =
      (fun x => ∃ y, IU633.sat M.mem M.ordered (IU633.push y (s x)) a) from rfl]
    apply D.ex
    apply l (A:=A.up) (s:=fun x => IU633.push x.2 (s x.1))
    rintro (_|i)
    · exact V.last A
    · exact (h i).up
  | all a l =>
    change D A (fun x => ∀ y, IU633.sat M.mem M.ordered (IU633.push y (s x)) a)
    apply D.all
    apply l (A:=A.up) (s:=fun x => IU633.push x.2 (s x.1))
    rintro (_|i)
    · exact V.last A
    · exact (h i).up

theorem pairBound {x y Z : M.obj} (a : M.mem x Z) (b : M.mem y Z) :
    M.mem (M.pair x y) (M.power Z) := by
  apply (M.power_spec _ _).mpr
  intro z hz
  rcases (M.pair_spec _ _ _).mp hz with rfl|rfl
  · exact a
  · exact b

def cart (M : Model.{u}) (a b : M.obj) := pick M.empty (fun c =>
  ∀ z, M.mem z c ↔ ∃ x y, z = M.ordered x y ∧ M.mem x a ∧ M.mem y b)

theorem cart_spec (z a b : M.obj) : M.mem z (cart M a b) ↔
    ∃ x y, z = M.ordered x y ∧ M.mem x a ∧ M.mem y b := by
  let Z := M.sUnion (M.pair a b)
  obtain ⟨c,h⟩ := sep (M:=M) (M.power (M.power Z))
    (p:=fun w => ∃ x y, w = M.ordered x y ∧ M.mem x a ∧ M.mem y b) (by fo)
  have hc (w) : M.mem w c ↔ ∃ x y, w = M.ordered x y ∧ M.mem x a ∧ M.mem y b := by
    rw [h]
    refine ⟨And.right, fun k => ⟨?_,k⟩⟩
    obtain ⟨x,y,rfl,hx,hy⟩ := k
    have l : M.mem x Z := (M.union_spec _ _).mpr ⟨a,(M.pair_spec _ _ _).mpr (.inl rfl),hx⟩
    have r : M.mem y Z := (M.union_spec _ _).mpr ⟨b,(M.pair_spec _ _ _).mpr (.inr rfl),hy⟩
    exact pairBound (M:=M) (pairBound (M:=M) l l) (pairBound (M:=M) l r)
  unfold cart
  rw [pick_spec (p:=fun c => ∀ w, M.mem w c ↔ ∃ x y,
    w = M.ordered x y ∧ M.mem x a ∧ M.mem y b) hc
      (fun t ht => M.ext _ _ (fun w => (ht w).trans (hc w).symm))]
  exact hc z

def model (M : Model.{u}) : IU633.M M.obj where
  r := M.mem
  up := M.pair
  op := M.ordered
  prod := cart M
  pow := M.power
  ext := M.ext _ _
  asym := by
    intro x y h k
    have hx := (M.pair_spec x y x).mpr (.inl rfl)
    have hy := (M.pair_spec x y y).mpr (.inr rfl)
    obtain ⟨t,ht,u⟩ := M.foundation (M.pair x y) (fun e => M.empty_spec _ (e ▸ hx))
    rcases (M.pair_spec _ _ _).mp ht with rfl|rfl
    · exact u _ k hy
    · exact u _ h hx
  up_spec := fun x a b => M.pair_spec a b x
  kur := fun _ _ => rfl
  prod_spec := cart_spec (M:=M)
  pow_spec := fun x a => M.power_spec a x
  sep := fun a p => sep (M:=M) a (formDef p (s:=fun x _ => x) (fun _ => V.root M))

end IU633FO
