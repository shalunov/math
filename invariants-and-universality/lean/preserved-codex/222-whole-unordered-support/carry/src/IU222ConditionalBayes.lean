import IU222BayesCode
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P : Real M → Prop} {X Y W : Real M → Real M}
  {I T : N M → Real M → Prop}

theorem vacuous_null {B : Real M → Prop} (h : ∀ r, B r → False) : Vanishes B := by
  intro k
  obtain ⟨t,m⟩ := mark_set (M:=M) (fun i _ => i < 0)
    ((Num.norm (V.root M)).lo.lt (Num.const _))
  refine ⟨t,(bound_iff _ _).mpr ?_,fun r a => (h r a).elim⟩
  intro j
  have z : ∀ i, ¬ IU821FO.Hit t k j i := by
    rintro _ ⟨_,_,_,_,v,_⟩
    exact lt0 _ ((m _ _).mp v)
  rw [charge,(Card.zero z).value,zero_stretch]; exact zle _

theorem conflict_null (ad : AD M) (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (z : SignalD M W) (u : ChoiceDef M I) (t : ChoiceDef M T) (i j w v a b c d e f : N M) :
    Vanishes (BayesConflict P X Y W I T i j w v a b c d e f) := by
  by_cases h : Branch P X Y W I i w v
  · intro k
    by_cases l : weighted (weighted b d) e < weighted (weighted a c) f
    · apply (product_high_null ad p x y z u t h j l k).sub
      exact fun _ g => (g.2.resolve_right (fun q => nlt (.inr l) q.1)).2
    by_cases m : weighted (weighted a c) f < weighted (weighted b d) e
    · apply (product_low_null ad p x y z u t h j m k).sub
      exact fun _ g => (g.2.resolve_left (fun q => l q.1)).2
    exact vacuous_null (fun _ g => Or.elim g.2 (fun q => l q.1) (fun q => m q.1)) k
  exact vacuous_null fun _ g => h g.1

/-- A product identity in separated rational tests. Every pair of lower
bounds gives a lower bound on the result and every pair of upper bounds
gives an upper bound. The bounds allow zero factors. -/
def ProductBounds (U V R : N M → N M → Prop) :=
  ∀ a b c d e f,
    (U a b → V c d → ¬R e f → weighted (weighted a c) f ≤ weighted (weighted b d) e) ∧
    (¬U a b → ¬V c d → R e f → weighted (weighted b d) e ≤ weighted (weighted a c) f)

def Reading (P : Real M → Prop) (X Y : Real M → Real M) (T : N M → Real M → Prop)
    (i w : N M) (r : Real M) (a b : N M) := Prob P X Y T i w a b r

def BayesOn (P : Real M → Prop) (X Y W : Real M → Real M) (I T : N M → Real M → Prop)
    (r : Real M) :=
  ∀ i j w v, Branch P X Y W I i w v → History P X w r → I i r →
    ProductBounds (Reading P X Y I i w r) (Reading P X W T j v r)
      (Reading P X Y (BothTests I T) (cp i j) w r)

/-- Almost sure tested Bayes on the full observation, simultaneously
for every internally coded refinement in the two banks. -/
theorem conditional_bayes (ad : AD M) (p : Region M P) (x : SignalD M X)
    (y : SignalD M Y) (z : SignalD M W) (u : ChoiceDef M I) (t : ChoiceDef M T) :
    AE M (BayesOn P X Y W I T) := by
  have b : ChoiceDef M (Violation P X Y W I T) := violationD p x y z u t
  have d : Region M (fun r => ∀ k, ¬Violation P X Y W I T k r) := by
    intro Γ A r v
    exact D.allN (b (Num.norm (V.last _)) v.up).neg
  have g : AE M (fun r => ∀ k, ¬Violation P X Y W I T k r) := by
    apply (raw_law ad d).mpr
    intro k
    apply (thin_sum ad b (k:=k) (fun _ => conflict_null ad p x y z u t _ _ _ _ _ _ _ _ _ _ _)).sub
    intro r h
    obtain ⟨i,e⟩ := not_forall.mp h
    exact ⟨i,not_not.mp e⟩
  apply g.imp
  intro r h i j w v l m n a b c d e f
  have v := h (cp (cp (cp i j) (cp w v)) (cp (cp a b) (cp (cp c d) (cp e f))))
  simp only [Violation,lo_cp,hi_cp] at v
  exact ⟨fun x y z => (total _ _).resolve_right fun s => v
    ⟨l,.inl ⟨s,m,n,x,y,z⟩⟩,
    fun x y z => (total _ _).resolve_right fun s => v ⟨l,.inr ⟨s,m,n,x,y,z⟩⟩⟩

end IU222FO.Decode
