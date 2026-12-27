import IU4102TreePaths
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}

theorem SameWord.movePrefix (H : ZF V) (same : SameWord p q k)
    (ok : ord k) (nk : n ∈ k) (pt : PhysicalPrefix w p n t) :
    PhysicalPrefix w q n t := by
  obtain ⟨d,dw,nd,pt⟩ := pt
  obtain ⟨h,ph⟩ := pastExists H q d
  have eq := pastEqualityFromValues H ph pt (fun j jd v =>
    (same j v (subOfLe ok (succLt H ok nd nk) j jd)).symm)
  exact ⟨d,dw,nd,eq ▸ ph⟩

theorem SameWord.moveEntry (H : ZF V) (same : SameWord p q k)
    (ok : ord k) (nk : n ∈ k) (digit : MovedDigit w L W U i p n y) :
    MovedDigit w L W U i q n y := by
  obtain ⟨t,⟨r,m,l,e,⟨b,f,nr,pt,rf,bm⟩,ml,re,tl⟩,ty⟩ := digit
  exact ⟨t,⟨r,m,l,e,⟨b,f,nr,same.movePrefix H ok nk pt,rf,bm⟩,ml,re,tl⟩,ty⟩

theorem MovedPath.isometry (H : ZF V) (a : MovedPath w L W U i p q)
    (b : MovedPath w L W U i x y) (ok : ord k) (same : SameWord p x k) : SameWord q y k := by
  intro n v nk
  rw [a.2 n v,b.2 n v]
  exact and_congr_right fun _ =>
    ⟨same.moveEntry H ok nk,same.symm.moveEntry H ok nk⟩

theorem TreeAction.pathHomeomorphism (H : ZF V) (per : TreeAction w a L W U)
    (trees : AddressTrees w a L W) (ia : i ∈ a) (li : lim i) :
    ∃ r, OpenParam w r ∧ inj r ∧ onto r (RealStream w) ∧
      (∀ p q, maps p w w → maps q w w → (val r p q ↔ CarriesPath w L W U i p q)) ∧
      ∀ p q x y k, val r p q → val r x y → k ∈ w →
        (SameWord p x k ↔ SameWord q y k) := by
  obtain ⟨r,gr,ir,sr,read⟩ := per.allPaths H trees ia li
  obtain ⟨U',inv,rev⟩ := per.inverse H
  have move {p q : V} (pq : val r p q) : MovedPath w L W U i p q := by
    obtain ⟨gp,gq⟩ := typed gr pq
    exact (per.pathExact H trees ia li gp gq).mpr ((read p q gp gq).mp pq)
  have back {p q : V} (pq : val r p q) : MovedPath w L W U' i q p :=
    (per.pathReverse H inv rev trees ia li (typed gr pq).1 (typed gr pq).2).mp (move pq)
  have eq (p q x y k : V) (pq : val r p q) (xy : val r x y) (kw : k ∈ w) :
      SameWord p x k ↔ SameWord q y k :=
    ⟨(move pq).isometry H (move xy) (ordMember (omegaOrd H trees.nats) kw),
      (back pq).isometry H (back xy) (ordMember (omegaOrd H trees.nats) kw)⟩
  refine ⟨r,⟨gr,fun p q k pq kw => ⟨k,kw,fun x y xy => (eq p q x y k pq xy kw).mp⟩,?_⟩,
    ir,sr,read,eq⟩
  intro p q k pq kw
  refine ⟨k,kw,?_⟩
  intro y gy e
  obtain ⟨x,xy⟩ := sr y gy
  exact ⟨x,xy,(eq p q x y k pq xy kw).mpr e⟩


end IU4102.Native
