import IU892Incidence
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
open IU823FO (N S plus)
universe u
variable {X : Type u} [L.Structure X] {w c mu f g F G a b d v x y z i j k m n t s u' H U V R T : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w) (hm : Probability mu c w)
local notation "B" => native Z hw

theorem double_count {t n d : N B} (h : Graph H n.v) (u : CardAs t.v U)
    (inside : ∀ i s, Get H i s → Sub s U) (pos : Sub T n.v) (l : CardAs d.v T)
    (a b c : N B)
    (mass : ∀ i s, i ∈ₘ T → Get H i s → ∃ p : N B, CardAs p.v s ∧ a ≤ times p b)
    (count : ∀ x, x ∈ₘ U → ∃ K, (∀ i s, i ∈ₘ T → Get H i s → x ∈ₘ s → i ∈ₘ K) ∧
      ∃ p : N B, CardAs p.v K ∧ times p c ≤ n) :
    ∃ p : N B, times d a ≤ times p b ∧ times p c ≤ times t n := by
  obtain ⟨P,m⟩ := Z.product T U
  obtain ⟨V,g⟩ := Z.cut P (fun e => ∃ i x s, OP (e arg) i x ∧ Get (e (param H)) i s ∧ x ∈ₘ s)
    (by apply D.ex; apply D.ex; apply D.ex; apply D.conj; apply D.OP; apply D.conj
        apply D.Get; apply D.atom)
  change ∀ v, v ∈ₘ V ↔ v ∈ₘ P ∧ ∃ i x s, OP v i x ∧ Get H i s ∧ x ∈ₘ s at g
  have r {v i x} (pair : OP v i x) :
      v ∈ₘ V ↔ i ∈ₘ T ∧ ∃ s, Get H i s ∧ x ∈ₘ s := by
    rw [g v]
    constructor
    · rintro ⟨l,i',x',s,k,u,q⟩
      obtain ⟨rfl,rfl⟩ := pair.inj k
      obtain ⟨j,y,t,_,p⟩ := (m _).mp l
      exact ⟨(p.inj pair).1 ▸ t,s,u,q⟩
    rintro ⟨iT,s,u,q⟩
    exact ⟨m.get iT (inside _ _ u _ q) pair,i,x,s,pair,u,q⟩
  have row : ∃ p : N B, CardAs p.v V ∧ times d a ≤ times p b := by
    refine incidence_bound Z hw false a b l ?_ ?_
    · intro v w
      obtain ⟨i,x,t,_,pair⟩ := (m v).mp ((g v).mp w).1
      exact ⟨i,x,t,pair⟩
    intro i it
    obtain ⟨s,y⟩ := h.2.1 _ (pos _ it)
    refine ⟨s,?_,mass i s it y⟩
    intro x
    constructor
    · intro xs
      obtain ⟨v,p⟩ := Z.op i x
      exact ⟨v,(r p).mpr ⟨it,s,y,xs⟩,p⟩
    rintro ⟨v,l,p⟩
    obtain ⟨a,e,t⟩ := ((r (i:=i) (x:=x) p).mp l).2
    exact h.2.2 _ _ _ e y ▸ t
  have col : ∃ q : N B, CardAs q.v V ∧ times q c ≤ times t n := by
    refine incidence_bound Z hw true n c u ?_ ?_
    · intro v w
      obtain ⟨i,x,_,t,pair⟩ := (m v).mp ((g v).mp w).1
      exact ⟨x,i,t,pair⟩
    intro x xu
    obtain ⟨K,inc,p,cp,le⟩ := count x xu
    obtain ⟨I,o⟩ := Z.cut T (fun e => ∃ s, Get (e (param H)) (e arg) s ∧ e (param x) ∈ₘ s)
      (by apply D.ex; apply D.conj; apply D.Get; apply D.atom)
    change ∀ i, i ∈ₘ I ↔ i ∈ₘ T ∧ ∃ s, Get H i s ∧ x ∈ₘ s at o
    have f : Sub I K := by
      intro i l
      obtain ⟨it,s,q,y⟩ := (o _).mp l
      exact inc _ _ it q y
    obtain ⟨j,jw,cj⟩ := finite_subset Z hw p.ok cp f
    let q : N B := ⟨j,jw⟩
    refine ⟨I,?_,q,cj,IU823FO.ll (times_le c (cards_le Z hw (i:=q) cj cp (emb_of_sub Z f))) le⟩
    intro i
    constructor
    · intro l
      obtain ⟨v,p⟩ := Z.op i x
      exact ⟨v,(r p).mpr ((o _).mp l),p⟩
    rintro ⟨v,q,p⟩
    exact (o _).mpr ((r (i:=i) (x:=x) p).mp q)
  obtain ⟨p,hp,o⟩ := row
  obtain ⟨q,hq,l⟩ := col
  obtain rfl := cards_eq Z hw hp hq
  exact ⟨p,o,l⟩

#print axioms double_count
end IU892Transfer
