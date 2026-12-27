import IU222FibreWitness
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P : Real M → Prop} {X Y W : Real M → Real M} {I T : N M → Real M → Prop}

theorem bayesOnD (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (z : SignalD M W) (u : ChoiceDef M I) (t : ChoiceDef M T) :
    Region M (BayesOn P X Y W I T) := by
  intro Γ A r s
  have h : D A (fun a => ∀ k, ¬Violation P X Y W I T k (r a)) := D.allN (violationD p x y z u t (Num.norm (V.last _)) s.up).neg
  apply h.congr
  intro γ
  constructor
  · intro l i j w v g m n a b c d e f
    have v := l (cp (cp (cp i j) (cp w v)) (cp (cp a b) (cp (cp c d) (cp e f))))
    simp only [Violation,lo_cp,hi_cp] at v
    exact ⟨fun x y z => (total _ _).resolve_right fun s => v
      ⟨g,.inl ⟨s,m,n,x,y,z⟩⟩,
      fun x y z => (total _ _).resolve_right fun s => v ⟨g,.inr ⟨s,m,n,x,y,z⟩⟩⟩
  rintro h k ⟨l,⟨g,m,n,q,o,j⟩|⟨g,m,n,q,o,j⟩⟩
  · exact nlt ((h _ _ _ _ l m n _ _ _ _ _ _).1 q o j) g
  exact nlt ((h _ _ _ _ l m n _ _ _ _ _ _).2 q o j) g

def EveryChild (P : Real M → Prop) (X Y : Real M → Real M) (I T : N M → Real M → Prop)
    (r : Real M) :=
  ∀ i j w v, Branch P X Y Y I i w v → History P X w r →
    ProductBounds (Reading P X Y I i w r) (Reading P X Y T j v r)
      (Reading P X Y (BothTests I T) (cp i j) w r)

/-- Simultaneous updates for all child words, including a child that
was not observed. If its conditional mass is zero, neither the child
nor its intersection can have a positive lower reading. -/
theorem every_child (ad : AD M) (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (u : ChoiceDef M I) (t : ChoiceDef M T) : AE M (EveryChild P X Y I T) := by
  let G := BayesOn P X Y Y I T
  have g : Region M G := bayesOnD p x y y u t
  have q : AE M G := conditional_bayes ad p x y y u t
  apply ((realizes_ae ad p g q x y u).both (realizes_ae ad p g q x y (bothTestsD u t))).imp
  intro r l i j w v h m a b c d e f
  have same (s : Real M) (k : History P X w s) (z : Y s = Y r) (n : I i s) (o : G s) :
      ProductBounds (Reading P X Y I i w r) (Reading P X Y T j v r)
        (Reading P X Y (BothTests I T) (cp i j) w r) := by
    have e := o i j w v h k n
    unfold Reading Prob at e ⊢
    rwa [z] at e
  constructor
  · intro g b' c'
    obtain ⟨s,k,z,n,o⟩ := l.1 _ _ _ _ m g
    exact ((same s k z n o) _ _ _ _ _ _).1 g b' c'
  intro g b' c'
  obtain ⟨s,k,z,n,o⟩ := l.2 _ _ _ _ m c'
  simp only [BothTests,lo_cp,hi_cp] at n
  exact ((same s k z n.1 o) _ _ _ _ _ _).2 g b' c'

end IU222FO.Decode
