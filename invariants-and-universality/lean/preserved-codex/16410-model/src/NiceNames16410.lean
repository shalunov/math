import AntichainChoice16410

/-! Turn an ordinary ground relation of pairs (n,p) into a single nice
name in the ground. Directedness and density prove correctness. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU16410
open ZFCModel
universe u

namespace ZFCModel
variable (M : ZFCModel.{u})

def compat (P x y : M.obj) := ∃ r, M.mem r P ∧ M.sub x r ∧ M.sub y r
def row (P a n x : M.obj) := M.mem x P ∧ ∃ p, M.mem p P ∧ M.atPair a n p ∧ M.sub p x
def antRow (P a n U : M.obj) :=
  (∀ x, M.mem x U → M.row P a n x) ∧
  (∀ x y, M.mem x U → M.mem y U → M.compat P x y → x = y) ∧
  ∀ y, M.row P a n y → ∃ x, M.mem x U ∧ M.compat P x y

theorem D.antRow (p a n u : Nat) :
    M.D (fun s => M.antRow (s p) (s a) (s n) (s u)) := by
  unfold ZFCModel.antRow row compat
  sets16410

theorem antichain_row (P a n : M.obj) :
    ∃ U, M.mem U (M.power P) ∧ M.antRow P a n U := by
  obtain ⟨A,hA⟩ := M.cut P (push P (push a (M.env n)))
    (fun s => ∃ p, M.mem p (s 1) ∧ M.atPair (s 2) (s 3) p ∧ M.sub p (s 0)) (by sets16410)
  change ∀ x, M.mem x A ↔ M.row P a n x at hA
  obtain ⟨c,hc⟩ := M.relate A A (M.env P)
    (fun s => ∃ r, M.mem r (s 2) ∧ M.sub (s 0) r ∧ M.sub (s 1) r) (by sets16410)
  change M.Rel A A c (M.compat P) at hc
  obtain ⟨U,sub,ant,hit⟩ := independent A c
    (fun x hx => (hc.2 x x hx hx).mpr ⟨x,((hA _).mp hx).1,fun _ h => h,fun _ h => h⟩)
    (fun x y hx hy h => by
      obtain ⟨r,hr,e,t⟩ := (hc.2 _ _ hx hy).mp h
      exact (hc.2 _ _ hy hx).mpr ⟨_,hr,t,e⟩)
  have bound := fun x hx => (hA x).mp (sub x hx)
  refine ⟨U,(M.laws.power_spec _ _).mpr (fun x hx => (bound x hx).1),bound,
    fun x y hx hy q => ant x y hx hy ((hc.2 _ _ (sub _ hx) (sub _ hy)).mpr q),?_⟩
  intro y hy
  obtain ⟨x,hx,e⟩ := hit _ ((hA _).mpr hy)
  exact ⟨x,hx,(hc.2 _ _ (sub _ hx) ((hA _).mpr hy)).mp e⟩

end ZFCModel
namespace GenericPair
variable (E : GenericPair.{u})


theorem read_row {P a n U : E.ground.obj} (hp : ∀ p, E.ground.mem p P ↔ E.ground.AddCondition p)
    (h : E.ground.antRow P a n U) :
    (∃ p, E.ground.AddCondition p ∧ E.extension.mem (E.includeGround p) E.generic ∧
      E.ground.atPair a n p) ↔
    ∃ p, E.ground.mem p U ∧ E.extension.mem (E.includeGround p) E.generic := by
  let M := E.ground
  constructor
  · rintro ⟨p,cond,hg,b⟩
    obtain ⟨d,hd⟩ := M.cut P (push U (M.env P))
      (fun s => (∃ x, M.mem x (s 1) ∧ M.sub x (s 0)) ∨
        ¬∃ x r, M.mem x (s 1) ∧ M.mem r (s 2) ∧ M.sub x r ∧ M.sub (s 0) r)
      (by sets16410)
    change ∀ q, M.mem q d ↔ M.mem q P ∧ ((∃ x, M.mem x U ∧ M.sub x q) ∨
      ¬∃ x r, M.mem x U ∧ M.mem r P ∧ M.sub x r ∧ M.sub q r) at hd
    have dense : M.Dense d := by
      refine ⟨fun q hq => (hp q).mp ((hd _).mp hq).1,?_⟩
      intro q hq
      by_cases k : ∃ x r, M.mem x U ∧ M.mem r P ∧ M.sub x r ∧ M.sub q r
      · obtain ⟨x,r,hx,hr,u,v⟩ := k
        exact ⟨r,(hd _).mpr ⟨hr,.inl ⟨x,hx,u⟩⟩,v⟩
      · exact ⟨q,(hd _).mpr ⟨(hp _).mpr hq,.inr k⟩,fun _ t => t⟩
    obtain ⟨q,hq,gq⟩ := E.meets _ dense
    rcases ((hd q).mp hq).2 with ⟨x,hx,s⟩|no
    · exact ⟨x,hx,E.weaker q x gq ((hp _).mp (h.1 x hx).1) s⟩
    obtain ⟨r,gr,u,v⟩ := E.directed p q hg gq
    obtain ⟨s,hs,e⟩ := E.conditions _ gr
    have eq := E.injective _ _ e
    subst s
    obtain ⟨x,hx,t,ht,l,k⟩ := h.2.2 r ⟨(hp _).mpr hs,p,(hp _).mpr cond,b,u⟩
    exact (no ⟨x,t,hx,ht,l,fun z hz => k z (v z hz)⟩).elim
  · rintro ⟨x,hx,gx⟩
    obtain ⟨_,p,hr,b,u⟩ := h.1 x hx
    exact ⟨p,(hp _).mp hr,E.weaker x p gx ((hp _).mp hr) u,b⟩

theorem nice_of_relation (a : E.ground.obj) (y : E.extension.obj)
    (h : ∀ n, E.ground.mem n E.ground.omega →
      (E.extension.mem (E.includeGround n) y ↔
        ∃ p, E.ground.AddCondition p ∧ E.extension.mem (E.includeGround p) E.generic ∧
          E.ground.atPair a n p)) : ∃ τ, E.Nice τ ∧ E.Reads τ y := by
  let M := E.ground
  obtain ⟨P,hP⟩ := M.poset
  obtain ⟨R,hR⟩ := M.relate M.omega (M.power P) (push P (M.env a))
    (fun s => M.antRow (s 2) (s 3) (s 0) (s 1)) (by apply D.antRow)
  change M.Rel M.omega (M.power P) R (M.antRow P a) at hR
  obtain ⟨τ,hτ,e⟩ := select hR (fun n _ => M.antichain_row P a n)
  refine ⟨τ,⟨_,hτ,?_⟩,fun n hn => (h n hn).trans (E.read_row hP (e _ hn))⟩
  intro n hn
  have t : E.Antichain (M.app τ n) := by
    refine ⟨fun x hx => (hP x).mp ((e _ hn).1 x hx).1,?_⟩
    rintro x z hx hz ⟨r,hr,u,v⟩
    exact (e _ hn).2.1 x z hx hz ⟨r,(hP _).mpr hr,u,v⟩
  exact ⟨t,E.build_ccc _ t⟩

end GenericPair
end IU16410
