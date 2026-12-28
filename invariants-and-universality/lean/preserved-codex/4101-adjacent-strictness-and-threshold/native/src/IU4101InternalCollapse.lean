import IU4103Alphabet
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101InternalCollapse
open IU4102 IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]

def Condition (w A f : V) : Prop := ∃ n, n ∈ w ∧ maps f n A

theorem conditions_exist (H : ZF V) (w A : V) (hw : omega w) :
    ∃ P : V, ∀ f, f ∈ P ↔ Condition w A f := by
  obtain ⟨B,hB⟩ := pairBound H w A
  obtain ⟨P,hP⟩ := H.2.2.2.2.2.1 B
  obtain ⟨R,hR⟩ := sep H P (Condition w A)
    (ex (both (.mem 0 2) (mapsF 1 0 3))) (push w fun _ => A)
    (by intros; simp only [Condition, exS, andS, sat, mapsS, push])
  refine ⟨R,fun f => (hR f).trans ⟨And.right,fun hf => ⟨(hP f).mpr ?_,hf⟩⟩⟩
  obtain ⟨n,nw,g⟩ := hf
  intro p hp
  obtain ⟨i,x,hi,hx,hm⟩ := g.1 p hp
  exact hB i x p ((omegaOrd H hw).1 n nw i hi) hx hm


theorem nonempty_conditions (w A : V) (hw : omega w) :
    ∃ p, Condition w A p := by
  obtain ⟨z,zw,hz⟩ := hw.1.1
  exact ⟨z,z,zw,fun p hp => (hz p hp).elim,fun i hi => (hz i hi).elim⟩

theorem dense_range (H : ZF V) {w A p x : V} (hw : omega w)
    (hp : Condition w A p) (hx : x ∈ A) :
    ∃ q, Condition w A q ∧ sub p q ∧ ∃ n, n ∈ w ∧ val q n x := by
  obtain ⟨n,nw,pm⟩ := hp
  obtain ⟨n',nw',s⟩ := hw.1.2 n nw
  obtain ⟨q,hq⟩ := appendExists H p n x
  obtain ⟨z,hz⟩ := pairExists H n x
  exact ⟨q,⟨n',nw',appendMaps H pm s hx hq⟩,
    fun z hz' => (hq z).mpr (.inl hz'),n,nw,⟨z,(hq z).mpr (.inr hz),hz⟩⟩

theorem extend_to (H : ZF V) {A p k j d : V} (pm : maps p k A) (kj : sub k j)
    (hd : d ∈ A) : ∃ q, maps q j A ∧ sub p q := by
  classical
  let R (x y : V) : Prop := val p x y ∨ (x ∉ k ∧ y = d)
  have out (x y : V) (_ : x ∈ j) (h : R x y) : y ∈ A := by
    obtain h|⟨_,rfl⟩ := h
    · exact (typed pm h).2
    · exact hd
  have single (x : V) (_ : x ∈ j) : ∃ y, ∀ z, R x z ↔ z = y := by
    by_cases xk : x ∈ k
    · obtain ⟨y,hy⟩ := pm.2 x xk
      exact ⟨y,fun z => ⟨fun h => h.elim (hy z).mp (fun hz => (hz.1 xk).elim),
        fun hz => .inl ((hy z).mpr hz)⟩⟩
    · exact ⟨d,fun z => ⟨fun h => h.elim (fun hz => (xk (typed pm hz).1).elim)
        And.right,fun hz => .inr ⟨xk,hz⟩⟩⟩
  obtain ⟨q,hq,read⟩ := makeGraph (A := el j) (B := el A) H
    ⟨j,fun _ => Iff.rfl⟩ R
    (ex (both (pairF 1 2 0) (alt (valF 3 2 0)
      (both (.imp (.mem 2 4) .bot) (.eq 0 5)))))
    (push p (push k fun _ => d))
    (by intros; simp only [R,exS,andS,orS,pairS,valS,sat,push]) out single
  refine ⟨q,hq,fun z hz => ?_⟩
  obtain ⟨x,y,xk,_,hxy⟩ := pm.1 z hz
  obtain ⟨z',hz',e⟩ := (read x y).mpr ⟨kj x xk,.inl ⟨z,hz,hxy⟩⟩
  exact pairEq H e hxy ▸ hz'

theorem dense_domain (H : ZF V) {w A p n d : V} (hw : omega w)
    (hp : Condition w A p) (hn : n ∈ w) (hd : d ∈ A) :
    ∃ q, Condition w A q ∧ sub p q ∧ ∃ x, val q n x := by
  obtain ⟨k,kw,m⟩ := hp
  have ow := omegaOrd H hw
  rcases compareOrd H (ordMember ow hn) (ordMember ow kw) with (nk|eq)|kn
  · exact ⟨p,⟨k,kw,m⟩,fun _ h => h,total m nk⟩
  · subst k
    obtain ⟨j,jw,s⟩ := hw.1.2 n hn
    obtain ⟨q,hq,inc⟩ := extend_to H m
      (fun x hx => (s x).mpr (.inl hx)) hd
    exact ⟨q,⟨j,jw,hq⟩,inc,total hq (succMem s)⟩
  · obtain ⟨j,jw,s⟩ := hw.1.2 n hn
    obtain ⟨q,hq,inc⟩ := extend_to H m
      (fun x hx => (s x).mpr (.inl ((ow.2 n hn) k kn x hx))) hd
    exact ⟨q,⟨j,jw,hq⟩,inc,total hq (succMem s)⟩

end IU4101InternalCollapse
