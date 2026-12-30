import IU13BMountProjection
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {Q κ Λ E F H T R P G d a b i j g S B C U : M.obj}
namespace Plane
variable (p : Plane M Q κ Λ E F H T R P G) (o : OrderProjection M κ Λ F H)
    (dq : M.mem d Q) (id' : M.Map d κ κ) (fixd : ∀ i, M.mem i κ → M.app d i = i)
include p o dq id' fixd

theorem seed_lt (bl : M.mem b Λ) (ab : M.mem a b) : M.mem (ev M G d a) (ev M G d b) := by
  have m : M.Map d κ Q := ⟨id'.1,fun _ ik => ⟨p.loc.trans _ p.crit _ (id'.2 _ ik).1,(id'.2 _ ik).2⟩⟩
  have pf : PartialFunctionOn M κ Q d κ := ⟨fun _ h => h,LevyGraph.of_map m⟩
  have al := o.big _ bl _ ab
  obtain ⟨_,c⟩ := M.cartesian κ κ
  obtain ⟨S,_,k⟩ := actual_short_binary_test c pf pf false
  obtain ⟨B,f⟩ := p.dom _ _ _ _ dq dq pf pf false S k
  have rel i j (ik : M.mem i κ) (jk : M.mem j κ) : M.atPair S i j ↔ M.mem i j := by
    rw [row_test k]
    constructor
    · rintro ⟨x,y,u,v,t⟩
      change M.mem x y at t
      rwa [←map_at id' u,←map_at id' v,fixd i ik,fixd j jk] at t
    intro h
    exact ⟨_,_,(id'.2 _ ik).2,(id'.2 _ jk).2,show M.mem (M.app d i) (M.app d j) by
      rwa [fixd i ik,fixd j jk]⟩
  exact (p.edge _ _ ((p.total dq m al).stock p.terms) ((p.total dq m bl).stock p.terms)).mpr
    ⟨_,_,_,_,_,_,rfl,rfl,k,f,(o.order _ _ f rel _ _ al bl).mpr ab⟩

theorem seed_below (bl : M.mem b Λ) {z : M.obj} (e : M.mem z (ev M G d b)) :
    ∃ a, M.mem a b ∧ ev M G d a = z := by
  have m : M.Map d κ Q := ⟨id'.1,fun _ ik => ⟨p.loc.trans _ p.crit _ (id'.2 _ ik).1,(id'.2 _ ik).2⟩⟩
  have pf : PartialFunctionOn M κ Q d κ := ⟨fun _ h => h,LevyGraph.of_map m⟩
  have t := (p.total dq m bl).stock p.terms
  obtain ⟨g,a,h,rfl⟩ := p.term (p.trans _ (p.map.2 _ t).1 _ e)
  obtain ⟨_,_,_,_,S,C,i,j,r,u,v⟩ := (p.edge _ _ (h.stock p.terms) t).mp e
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) i
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) j
  obtain ⟨_,_,pg,_,_⟩ := h.2.2
  obtain ⟨_,c⟩ := M.cartesian κ κ
  obtain ⟨Z,_,k⟩ := actual_short_binary_test c pg pf true
  obtain ⟨B,f⟩ := p.dom _ _ _ _ h.1 dq pg pf true Z k
  have test i j (_ik : M.mem i κ) (jk : M.mem j κ) :
      M.atPair S i j ↔ ∃ w, M.mem w j ∧ M.atPair Z i w := by
    rw [row_test r]
    constructor
    · rintro ⟨x,y,ix,jy,t'⟩
      change M.mem x y at t'
      rw [←map_at id' jy,fixd _ jk] at t'
      have xk := o.small _ jk _ t'
      exact ⟨_,t',(row_test k).mpr ⟨x,_,ix,(id'.2 _ xk).2,(fixd _ xk).symm⟩⟩
    rintro ⟨w,wj,z⟩
    obtain ⟨x,y,ix,wy,xy⟩ := (row_test k).mp z
    have wk := o.small _ jk _ wj
    change x = y at xy
    rw [←map_at id' wy,fixd _ wk] at xy
    exact ⟨x,_,ix,(id'.2 _ jk).2,show M.mem x (M.app d j) by rwa [xy,fixd _ jk]⟩
  obtain ⟨w,wb,bw⟩ := o.binary p.cube u f test h.2.1 bl v
  have wt := (p.total dq m (o.big _ bl _ wb)).stock p.terms
  exact ⟨_,wb,((p.eq _ _ (h.stock p.terms) wt).mpr ⟨_,_,_,_,_,_,rfl,rfl,k,f,bw⟩).symm⟩

theorem seed_value : ∀ b, M.mem b Λ → ev M G d b = b := by
  obtain ⟨D,l⟩ := M.cut Λ (push G (M.env d))
    (fun s => ∃ q x, q = M.ordered (s 2) (s 0) ∧ M.atPair (s 1) q x ∧ x ≠ s 0) (by sets16410)
  change ∀ b, M.mem b D ↔ M.mem b Λ ∧ ∃ q x, q = M.ordered d b ∧ M.atPair G q x ∧ x ≠ b at l
  have m : M.Map d κ Q := ⟨id'.1,fun _ ik => ⟨p.loc.trans _ p.crit _ (id'.2 _ ik).1,(id'.2 _ ik).2⟩⟩
  have bad b (bl : M.mem b Λ) (ne : ev M G d b ≠ b) : M.mem b D :=
    (l _).mpr ⟨bl,_,_,rfl,(p.map.2 _ ((p.total dq m bl).stock p.terms)).2,ne⟩
  intro c cl
  by_contra no
  obtain ⟨b,bd,min⟩ := M.laws.foundation _ (nonempty_set (bad _ cl no))
  obtain ⟨bl,_,_,rfl,q,n⟩ := (l _).mp bd
  have fixb i (ib : M.mem i b) : ev M G d i = i :=
    Classical.byContradiction fun neq => min _ ib (bad i (o.big _ bl _ ib) neq)
  apply n
  rw [←map_at p.map q]
  apply M.laws.ext
  intro x
  constructor
  · intro xb
    obtain ⟨i,ib,rfl⟩ := p.seed_below o dq id' fixd bl xb
    rwa [fixb _ ib]
  intro xb
  exact fixb _ xb ▸ p.seed_lt o dq id' fixd bl xb

end Plane
end IU13B1.Neeman
