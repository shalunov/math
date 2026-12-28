import SharpTruthBisim
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {D A L R Q H K B S D' A' L' R' Q' H' S' : V.obj}

def sharpCrossEdgeMatch (V : ZFCModel.{0}) (B E E' : V.obj) : Prop :=
  ∀ p q, V.atPair B p q →
    (∀ x, V.atPair E p x → ∃ y, V.atPair E' q y ∧ V.atPair B x y) ∧
    (∀ y, V.atPair E' q y → ∃ x, V.atPair E p x ∧ V.atPair B x y)

/-- Set-coded bisimulation invariance of the actual internal Tarski
table. The comparison is proved by the model's Foundation on the
real internal set of bad ranks. -/
theorem sharp_cross_truth_bisim (rank : V.Map K D V.omega)
    (children : sharpChildren V D K L R H)
    (truth : ∀ i, V.mem i S ↔ V.mem i D ∧ sharpTruthStep V A L R Q H S i)
    (truth' : ∀ i, V.mem i S' ↔ V.mem i D' ∧ sharpTruthStep V A' L' R' Q' H' S' i)
    (domain : ∀ p q, V.atPair B p q → V.mem p D ∧ V.mem q D')
    (atom : ∀ p q, V.atPair B p q → (V.mem p A ↔ V.mem q A'))
    (quant : ∀ p q, V.atPair B p q → (V.mem p Q ↔ V.mem q Q'))
    (left : sharpCrossEdgeMatch V B L L') (right : sharpCrossEdgeMatch V B R R')
    (body : sharpCrossEdgeMatch V B H H') :
    ∀ p q, V.atPair B p q → (V.mem p S ↔ V.mem q S') := by
  obtain ⟨F,hF⟩ := V.cut V.omega (push K (push B (push S (V.env S'))))
    (fun s => ∃ p q, V.atPair (s 1) p (s 0) ∧ V.atPair (s 2) p q ∧
      ¬ (V.mem p (s 3) ↔ V.mem q (s 4))) (by int16410)
  change ∀ n, V.mem n F ↔ V.mem n V.omega ∧
    (∃ p q, V.atPair K p n ∧ V.atPair B p q ∧ ¬ (V.mem p S ↔ V.mem q S')) at hF
  intro p q b
  apply Classical.byContradiction
  intro bad
  have r := (rank.2 p (domain p q b).1)
  have e := (hF _).mpr ⟨r.1,p,q,r.2,b,bad⟩
  obtain ⟨n,hn,min⟩ := V.laws.foundation F (nonempty_set e)
  obtain ⟨_,u,v,ruv,buv,fail⟩ := (hF n).mp hn
  obtain ⟨hu,hv⟩ := domain u v buv
  have near (x y : V.obj) (edge : V.atPair L u x ∨ V.atPair R u x ∨ V.atPair H u x)
      (bxy : V.atPair B x y) : V.mem x S ↔ V.mem y S' := by
    obtain ⟨dx,lx⟩ := children u x hu edge
    have rr := rank.2 x dx
    apply Classical.byContradiction
    intro diff
    exact min _ ((map_at rank ruv) ▸ lx) ((hF _).mpr ⟨rr.1,x,y,rr.2,bxy,diff⟩)
  apply fail
  rw [truth u,truth' v]
  apply and_congr ⟨fun _ => hv,fun _ => hu⟩
  unfold sharpTruthStep
  apply or_congr (atom u v buv)
  apply or_congr
  · constructor
    · rintro ⟨x,y,l,r,a⟩
      obtain ⟨x',l',xx⟩ := (left u v buv).1 x l
      obtain ⟨y',r',yy⟩ := (right u v buv).1 y r
      exact ⟨x',y',l',r',(imp_congr (near x x' (.inl l) xx) (near y y' (.inr (.inl r)) yy)).mp a⟩
    · rintro ⟨x',y',l',r',a⟩
      obtain ⟨x,l,xx⟩ := (left u v buv).2 x' l'
      obtain ⟨y,r,yy⟩ := (right u v buv).2 y' r'
      exact ⟨x,y,l,r,(imp_congr (near x x' (.inl l) xx) (near y y' (.inr (.inl r)) yy)).mpr a⟩
  · apply and_congr (quant u v buv)
    constructor
    · intro w y edge
      obtain ⟨x,old,b⟩ := (body u v buv).2 y edge
      exact (near x y (.inr (.inr old)) b).mp (w x old)
    · intro w x edge
      obtain ⟨y,new,b⟩ := (body u v buv).1 x edge
      exact (near x y (.inr (.inr edge)) b).mpr (w y new)

end IU13B2.Dyadic.InternalTree.Loom
