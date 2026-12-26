import IU892PatternsGrid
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

def TicketRow (a G T i o : X) := ∀ t, t ∈ₘ a ↔ ∃ r b, r ∈ₘ T ∧ Get r i o ∧ Get G r b ∧ t ∈ₘ b

theorem ticket_rows (Z : ZF X) (n o : X) (hG : Graph G T) :
    ∃ H, Graph H n ∧ ∀ i a, Get H i a → TicketRow a G T i o := by
  obtain ⟨s,hs⟩ := Z.collect hG
  refine Grouped.build Z n (fun e => ∀ t, t ∈ₘ e sndV ↔ ∃ r b, r ∈ₘ e (par T) ∧
    Get r (e fstV) (e (par o)) ∧ Get (e (par G)) r b ∧ t ∈ₘ b)
    (by apply D.all; apply D.iff; apply D.atom; apply D.ex; apply D.ex
        apply D.conj; apply D.atom; apply D.conj; apply D.Get; apply D.conj; apply D.Get; apply D.atom) ?_
  intro i _
  obtain ⟨a,q⟩ := Z.cut s (fun e => ∃ r b, r ∈ₘ e (param T) ∧ Get r (e (param i))
    (e (param o)) ∧ Get (e (param G)) r b ∧ e arg ∈ₘ b)
    (by apply D.ex; apply D.ex; apply D.conj; apply D.atom; apply D.conj
        apply D.Get; apply D.conj; apply D.Get; apply D.atom)
  have h : TicketRow a G T i o := by
    intro t
    refine (q t).trans ⟨And.right,fun p => ⟨(hs _).mpr ?_,p⟩⟩
    obtain ⟨r,b,l,_,g,tb⟩ := p
    exact ⟨r,b,l,g,tb⟩
  exact ⟨a,h,fun _ p => Z.ext fun t => (p t).trans (h t).symm⟩

theorem ticket_support {o r l : X} (sep : SeparatedRows G) (g : Get G r l)
    (x : t ∈ₘ l) (e : TicketRow a G T i o) : t ∈ₘ a → Get r i o := by
  intro m
  obtain ⟨s,b,_,h,v,y⟩ := (e _).mp m
  have u : s = r := Classical.byContradiction fun ne => sep _ _ _ _ v g ne t y x
  exact u ▸ h

include hc hm in
theorem ticket_volume {d : N B} (d0 : 0 < d)
    (hb : Binary b) (hT : PowerOf T n b) (nc : CardAs d.v T)
    (grid : Grid mu G H T c d.v w) (nw : n ∈ₘ w)
    (hF : Graph F w) (bor : ∀ i a, Get F i a → BorelSet a c w)
    (cells : ∀ r v, Get G r v → Cell v r F n c (1 : N B).v)
    (hi : i ∈ₘ n) (h : Get F i a) (e : TicketRow s H T i (1 : N B).v) :
    ∃ p : N B, CardAs p.v s ∧ ¬ PositiveAt mu a p.v d.v := by
  obtain ⟨u,g⟩ := Z.cut T (fun e => Get (e arg) (e (param i)) (e (param (1 : N B).v))) (by apply D.Get)
  change ∀ r, r ∈ₘ u ↔ r ∈ₘ T ∧ Get r i (1 : N B).v at g
  obtain ⟨k,kw,cu⟩ := finite_subset Z hw d.ok nc (b:=u) (fun _ t => ((g _).mp t).1)
  have ua : SeqUnion a G u := by
    intro x
    constructor
    · intro xa
      obtain ⟨r,m,p⟩ := pattern_word Z hw hb nw hF x
      obtain ⟨v,y⟩ := grid.left.2.1 r ((hT _).mpr m)
      exact ⟨r,v,(g _).mpr ⟨(hT _).mpr m,(p _ _ hi h).mp xa⟩,y,
        (cells _ _ y x).mpr ⟨(bor _ _ h).1 _ xa,p⟩⟩
    rintro ⟨r,v,q,y,z⟩
    exact ((((cells _ _ y x).mp z).2 _ _ hi h)).mpr ((g _).mp q).2
  have us : SeqUnion s H u := by
    intro x
    rw [e x]
    constructor
    · rintro ⟨r,v,q,t,l,m⟩
      exact ⟨r,v,(g _).mpr ⟨q,t⟩,l,m⟩
    rintro ⟨r,v,q,l,m⟩
    exact ⟨r,v,((g _).mp q).1,((g _).mp q).2,l,m⟩
  obtain ⟨p,q,kp,cq,t,_⟩ := estimate_read Z hw (n:=⟨k,kw⟩) (grid_estimate Z hw hc hm
    d0 grid kw cu (fun _ t => ((g _).mp t).1) ua us)
  exact ⟨q,cq,fun r => kp.2.1 (pos_down Z hw hm d0 t r)⟩

#print axioms ticket_volume
end IU892Transfer
