import IU4103Prefix
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4103
open IU4102 Form
universe u
variable {V : Type u} [Membership V V]

def bad (x y : V) := (x ∈ y → False) ∧ (y ∈ x → False) ∧ (x = y → False)
def badF (x y : Nat) : F :=
  both (.imp (.mem x y) .bot) (both (.imp (.mem y x) .bot) (.imp (.eq x y) .bot))
theorem badS (s : Nat → V) (x y : Nat) : sat (badF x y) s ↔ bad (s x) (s y) := by
  simp only [badF,bad,andS,sat]

/-- Comparability inside one ordinal, by the model's foundation applied twice. -/
theorem comparable (H : ZF V) {t x y : V} (ht : ord t) (hx : x ∈ t) (hy : y ∈ t) :
    le x y ∨ y ∈ x := by
  apply Classical.byContradiction
  intro h
  have b : bad x y := ⟨fun e => h (.inl (.inl e)),fun e => h (.inr e),
    fun e => h (.inl (.inr e))⟩
  obtain ⟨D,d⟩ := sep H t (fun p => ∃ q : V, q ∈ t ∧ bad p q)
    (ex (both (.mem 0 2) (badF 1 0))) (fun _ => t)
    (by intro; simp only [exS,andS,badS,sat,push])
  obtain ⟨p,hp,kp⟩ := H.2.1 D (fun v => v x ((d x).mpr ⟨hx,y,hy,b⟩))
  obtain ⟨pt,r,rt,br⟩ := (d p).mp hp
  obtain ⟨E,e⟩ := sep H t (bad p) (badF 1 0) (fun _ => p)
    (by intro; simp only [badS,push])
  obtain ⟨q,hq,kq⟩ := H.2.1 E (fun v => v r ((e r).mpr ⟨rt,br⟩))
  obtain ⟨qt,pq,qp,ne⟩ := (e q).mp hq
  apply ne
  apply ext H
  intro z
  constructor
  · intro zp
    exact Classical.byContradiction fun zq =>
      kp z zp ((d z).mpr ⟨ht.1 _ pt _ zp,q,qt,zq,
        fun qz => qp (ht.2 _ pt _ zp _ qz),fun eq => qp (eq ▸ zp)⟩)
  · intro zq
    exact Classical.byContradiction fun zp =>
      kq z zq ((e z).mpr ⟨ht.1 _ qt _ zq,fun pz => pq (ht.2 _ qt _ zq _ pz),
        zp,fun eq => pq (eq.symm ▸ zq)⟩)

theorem upperPair (H : ZF V) {t x y : V} (ht : ord t) (hx : x ∈ t) (hy : y ∈ t) :
    ∃ z : V, z ∈ t ∧ sub x z ∧ sub y z := by
  rcases comparable H ht hx hy with (k|k)|k
  · exact ⟨y,hy,ht.2 _ hy _ k,fun _ l => l⟩
  · subst x
    exact ⟨y,hy,fun _ l => l,fun _ l => l⟩
  · exact ⟨x,hx,fun _ l => l,ht.2 _ hx _ k⟩
end IU4103
