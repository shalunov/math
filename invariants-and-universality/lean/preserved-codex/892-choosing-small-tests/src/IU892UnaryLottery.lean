import IU892Prepared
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

open IU.SmallTests.Grouped IU.SmallTests.Paste
open IU821FO (pow pow_pos)
variable {J A W P K h : X} (ad : AD w)
variable {Q X' L Y D' : X}


theorem schedule : ∃ Q, MapTo Q w w ∧ ∀ i : N B, Get Q i.v (pow (S i)).v := by
  have v : IU823FO.Inside (M:=B) (fun i => pow (S i)) :=
    IU823FO.graph_exists (IU821FO.stretchD (IU823FO.Num.const 1)
      (IU823FO.Num.norm (IU823FO.V.root _)).s)
  exact ⟨_,graph_map Z hw v.graph,graph_at Z hw v.graph⟩

include hm in
theorem fee {d : N B} (d0 : 0 < d) (s : Succ j d.v) (p : Budget mu a j) :
    Budget mu a d.v := by
  obtain rfl := BM.succ_eq Z s (canonicalSucc Z w d.v)
  intro o h u
  obtain rfl := uniq_one Z hw h
  apply p _ (one_spec Z hw)
  exact pos_le Z hw hm (IU823FO.tll d0 (.inr (IU823FO.next d))) (by
    rw [times_one,times_one]; exact .inr (IU823FO.next d)) u

include Z hw hc hm ad in
theorem unary_lottery (hH : PowerOf H n c) (hd : ProductOf D' H c) (ht : MapTo t D' c)
    (thin : ManyThin P n t c w) (hz : EmptySet z) :
    ∃ A, BankAt A w ∧ Ready A P n H z t c w ∧ ∀ i : N B, ∀ k L a E,
      ListAt A i.v k L → Get L a E → BorelSet E c w ∧ Budget mu E (pow (S i)).v := by
  obtain ⟨Q,hQ,ev⟩ := schedule Z hw
  obtain ⟨A,hA,plans⟩ := unary_bank Z hw ad hc hm hQ
  obtain ⟨G,l,ge⟩ := thin
  refine ⟨A,hA,⟨G,l,?_⟩,?_⟩
  · intro x xh xg s U ws cu i iw p q rat lt
    obtain ⟨d,u⟩ := hQ.total iw
    obtain ⟨r,v⟩ := rate_exists Z hw (hQ.range u)
    let r' : N B := ⟨r,v.1⟩
    let q' : N B := ⟨q,rat.2.1⟩
    let p' : N B := ⟨p,rat.1⟩
    obtain ⟨j,sj,rate,_⟩ := v.2
    let j' : N B := ⟨j,hw.1.2 _ _ (hQ.range u) sj⟩
    have j0 := as_pos Z hw (n:=j') ⟨d,BM.succ_hit sj⟩
    obtain ⟨m,mw,g⟩ := Growth.usable_growth Z hw ad hc hd ht xh
      ((ge x ((hH _).mp xh)).mp xg) ws cu (need r' q').ok
    refine ⟨m,mw,?_⟩
    intro k kw mk a b y read
    obtain ⟨r'',j'',rate',sj',slot⟩ := plans i k d a u y
    obtain rfl := rate_eq Z hw v rate'
    obtain rfl := BM.succ_eq Z sj sj'
    exact unary_fraction Z hw hc hm ad (p:=p') (q:=q') (r:=r') lt ht hz kw j0 rate slot read xh (g k kw mk)
  intro i k L a E y h
  obtain ⟨_,_,_,sj,_,_,_,_,_,_,_,raw,cond⟩ := plans _ _ _ _ (ev i) y
  obtain ⟨e,t⟩ := condition_read raw cond h
  exact ⟨e,fee Z hw hm (pow_pos _) sj t⟩

#print axioms unary_lottery
end IU892Transfer
