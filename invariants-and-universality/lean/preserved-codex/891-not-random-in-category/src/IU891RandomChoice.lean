import IU891RandomHull

/-! Select names of null supersets for the first-arm tests. The sets
themselves are recovered by uniqueness from the chosen internal graph. -/
open IU.SmallTests IU.SmallTests.DMeasure IU.SmallTests.Paste
noncomputable section
namespace IU891.Timed.RandomBank
universe u v
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4600
variable {X : Type u} [L.Structure X] {α : Type v}
variable {w c J W f B b a t H F P n i μ x y A Y d e G : X}

def GoodRows (H t e c w a : X) : Prop :=
  ∀ x, x ∈ₘ a ↔ x ∈ₘ H ∧ FirstGood t x e c w

theorem rowsD (H t e c w a : α) :
    D (fun v : α → X => GoodRows (v H) (v t) (v e) (v c) (v w) (v a)) := by
  unfold GoodRows
  apply D.all; apply D.iff; apply D.atom; apply D.conj; apply D.atom; apply D.FirstGood

theorem rows_exist (Z : ZF X) (H t e c w : X) : ∃ a, GoodRows H t e c w a :=
  Z.cut H (fun v => FirstGood (v (param t)) (v arg) (v (param e)) (v (param c))
    (v (param w))) (by apply D.FirstGood)

theorem good_up (sub : Sub a e) (h : FirstGood t x a c w) : FirstGood t x e c w := by
  obtain ⟨b,m,f⟩ := h
  exact ⟨b,m,fun y r u g h => sub _ (f y r u g h)⟩

theorem cover_up (Z : ZF X) (hw : Omega w) (hn : n ∈ₘ w) (hH : PowerOf H n c)
    (sub : Sub a e) (h : CoversFirst P n t a c w) : CoversFirst P n t e c w := by
  obtain ⟨B,lb,r⟩ := h
  obtain ⟨b,hb⟩ := rows_exist Z H t e c w
  refine ⟨b,large_mono Z hw hn lb ?_,fun x hx => (hb x).trans (and_iff_right ((hH x).mpr hx))⟩
  exact fun x hx xb => (hb x).mpr ⟨(hH x).mpr hx,good_up sub ((r x hx).mp xb)⟩

theorem named_cover (Z : ZF X) (hw : Omega w) (ad : AD w) (hc : CantorSpace c w)
    (hm : Probability μ c w) (hn : n ∈ₘ w) (hH : PowerOf H n c)
    (hJ : ListsPairs J w) (hW : ListsWords W w) (arm : FirstArm P n t c w) :
    ∃ y, y ∈ₘ c ∧ ∃ b, Reads J W c w y b ∧ NullBorel μ b c w ∧ CoversFirst P n t b c w := by
  obtain ⟨a,na,ha⟩ := arm μ hm
  have small := (na.1.outerNull_iff Z hw hm).mpr na
  obtain ⟨f,B,b,hf,_,un,diff,nb,ab,cl⟩ :=
    IU892Transfer.null_complement_exhaustion Z hw ad hc hm small
  obtain ⟨y,hy,dec⟩ := name_exhaustion Z hc hJ hW hf un diff cl
  exact ⟨y,hy,b,dec,nb,cover_up Z hw hn hH ab ha⟩

theorem choose_hulls (Z : ZF X) (hw : Omega w) (ad : AD w) (hc : CantorSpace c w)
    (hm : Probability μ c w) (hn : n ∈ₘ w) (hH : PowerOf H n c)
    (hF : Graph F w) (arms : ∀ i t, Get F i t → FirstArm P n t c w) :
    ∃ G, Graph G w ∧ (∀ i a, Get G i a → NullBorel μ a c w) ∧
      ∀ i t a, Get F i t → Get G i a → CoversFirst P n t a c w := by
  obtain ⟨W,J,_,ww,ws,jg,jp,_⟩ := Pairing.enumerations Z hw
  obtain ⟨p,hp⟩ := Z.product w c
  obtain ⟨Q,_,hq⟩ := Z.relation hp (fun v => ∃ t a, Get (v (par F)) (v fstV) t ∧
    Reads (v (par J)) (v (par W)) (v (par c)) (v (par w)) (v sndV) a ∧
    NullBorel (v (par μ)) a (v (par c)) (v (par w)) ∧
    CoversFirst (v (par P)) (v (par n)) t a (v (par c)) (v (par w)))
    (by
      apply D.ex; apply D.ex; apply D.conj; apply D.Get; apply D.conj; apply readsD
      apply D.conj; apply D.NullBorel; apply D.CoversFirst)
  change ∀ i y, Get Q i y ↔ i ∈ₘ w ∧ y ∈ₘ c ∧ ∃ t a, Get F i t ∧
    Reads J W c w y a ∧ NullBorel μ a c w ∧ CoversFirst P n t a c w at hq
  obtain ⟨Y,hY,sel⟩ := choose_reals Z hw ad hc (A:=Q) (by
    intro i hi
    obtain ⟨t,g⟩ := hF.2.1 i hi
    obtain ⟨y,hy,a,d,r⟩ := named_cover Z hw ad hc hm hn hH
      (J:=J) (W:=W) ⟨jg,jp⟩ ⟨ww,ws⟩ (arms i t g)
    exact ⟨y,hy,(hq i y).mpr ⟨hi,hy,t,a,g,d,r⟩⟩)
  obtain ⟨s,hs⟩ := Z.power c
  obtain ⟨G,hG,read⟩ := Z.makeMap w s (fun v => ∃ y, Get (v (par Y)) (v fstV) y ∧
    Reads (v (par J)) (v (par W)) (v (par c)) (v (par w)) y (v sndV))
    (by apply D.ex; apply D.conj; apply D.Get; apply readsD) (by
      intro i hi
      obtain ⟨y,gy⟩ := hY.total hi
      obtain ⟨_,_,_,a,_,d,na,_⟩ := (hq i y).mp (sel i y gy)
      refine ⟨a,⟨(hs a).mpr na.1.1,y,gy,d⟩,?_⟩
      rintro b ⟨_,z,gz,db⟩
      have eq := hY.single gz gy
      subst z
      exact Reads.unique Z db d)
  change ∀ i a, Get G i a → ∃ y, Get Y i y ∧ Reads J W c w y a at read
  have correct (i a : X) (g : Get G i a) :
      NullBorel μ a c w ∧ ∃ t, Get F i t ∧ CoversFirst P n t a c w := by
    obtain ⟨y,gy,d⟩ := read i a g
    obtain ⟨_,_,t,b,gt,db,nb,r⟩ := (hq i y).mp (sel i y gy)
    have eq := Reads.unique Z db d
    subst b
    exact ⟨nb,t,gt,r⟩
  refine ⟨G,hG.1,fun i a g => (correct i a g).1,?_⟩
  intro i t a gt ga
  obtain ⟨u,gu,h⟩ := (correct i a ga).2
  exact hF.2.2 i u t gu gt ▸ h

end IU891.Timed.RandomBank
