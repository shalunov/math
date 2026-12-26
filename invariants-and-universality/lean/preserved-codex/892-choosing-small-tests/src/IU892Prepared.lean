import IU892LotteryLists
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

def Ready (A P n H z t c w : X) : Prop :=
  ∃ G, Large P n G c w ∧ ∀ x, x ∈ₘ H → x ∈ₘ G →
    ∀ s U, Word s w → Cylinder U s c → ∀ j, j ∈ₘ w → ∀ p q,
    RatCode p q w → p ∈ₘ q → ∃ l, l ∈ₘ w ∧ ∀ k, k ∈ₘ w → l ∈ₘ k →
      ∀ a b, ListAt A j k a → ReadList a b z t z U H c w → Above b x p q w

include Z hw in
theorem ready_limiting (hp : Prefix P n c w) (hH : PowerOf H n c)
    (hA : BankAt A w) (r : Ready A P n H z t c w)
    (hJ : ListsPairs J w) (hW : ListsWords W w) (iw : i ∈ₘ w)
    (code : Code A J W z t H c w i V) : Limiting P n V c w := by
  obtain ⟨G,l,u⟩ := r
  obtain ⟨hV,s,U,R,e,y,g,q⟩ := code
  obtain ⟨a,h⟩ := Z.cut H (fun v => LimitAt (v (param V)) (v arg) (v (param w))) (by apply D.LimitAt)
  refine ⟨a,large_mono Z hw hp.1 l ?_,fun x hx =>
    (h _).trans ⟨And.right,fun p => ⟨(hH x).mpr hx,p⟩⟩⟩
  intro x hx xg
  have xh := (hH x).mpr hx
  refine (h _).mpr ⟨xh,?_⟩
  intro j p d jw rat lt
  obtain ⟨m,pair⟩ := hJ.hit Z iw jw
  obtain ⟨_,pm,_⟩ := id pair
  obtain ⟨k,kw,mass⟩ := u x xh xg s U ((hW.2 _).mp ⟨i,e⟩) y m
    (hJ.1.domain pm) p d rat lt
  obtain ⟨k',sk⟩ := Z.succ k
  refine ⟨k',hw.1.2 _ _ kw sk,?_⟩
  intro l lw t
  have kl : k ∈ₘ l := t.elim (fun a => a ▸ BM.succ_hit sk)
    (fun v => hw.transitive Z lw _ v _ (BM.succ_hit sk))
  obtain ⟨a,⟨f,v,h⟩⟩ := bank_slot (g.bank Z hJ hA iw) jw lw
  obtain ⟨b,t⟩ := bank_slot hV jw lw
  exact ⟨b,t,mass l lw kl a b ⟨f,g.from_global hA hJ pair v,h⟩ (read_list q ⟨f,v,h⟩ t)⟩

include Z hw ad hc in
theorem large_both (hp : Prefix P n c w) (a' : Large P n a c w) (b' : Large P n b c w) :
    ∃ u, Large P n u c w ∧ ∀ x, MapTo x n c → x ∈ₘ u → x ∈ₘ a ∧ x ∈ₘ b := by
  obtain ⟨F,e,q⟩ := build Z w (fun v => (EmptySet (v fstV) ∧ v sndV = v (par a)) ∨
    (¬ EmptySet (v fstV) ∧ v sndV = v (par b)))
    (by apply D.disj; apply D.conj; apply D.EmptySet; apply D.eq; apply D.conj
        apply D.neg; apply D.EmptySet; apply D.eq)
    (by intro i _
        by_cases h : EmptySet i
        · exact ⟨a,.inl ⟨h,rfl⟩,fun _ r => (r.resolve_right (fun l => l.1 h)).2⟩
        exact ⟨b,.inr ⟨h,rfl⟩,fun _ r => (r.resolve_left (fun l => h l.1)).2⟩)
  change ∀ i s, Get F i s → (EmptySet i ∧ s = a) ∨ (¬ EmptySet i ∧ s = b) at q
  obtain ⟨u,t,h⟩ := ordered_meets Z hw ad hc hp F e (by
    intro i s l
    rcases q _ _ l with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact a'
    exact b')
  obtain ⟨a₀,l⟩ := e.2.1 _ (0 : N B).ok
  obtain ⟨b₁,r⟩ := e.2.1 _ (1 : N B).ok
  have eq := ((q _ _ l).resolve_right (fun v => v.1 (zero_empty Z hw))).2
  have eq' := ((q _ _ r).resolve_left (fun v =>
    v.1 (0 : N B).v (IU823FO.next (0 : N B)))).2
  exact ⟨u,t,fun x m y => ⟨eq ▸ h x m y _ _ l,eq' ▸ h x m y _ _ r⟩⟩

#print axioms ready_limiting
#print axioms large_both
end IU892Transfer
