import FirstJump.SlackInternal

/-! Exact dyadic witnesses for the violation O > S + 1/10 in the model.
The code for every cut precedes the cone. The strip and the conditioning
word are part of the later finite tag. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.RecoveryInternal FirstJump.MassInternal FirstJump.SlackInternal
noncomputable section
namespace FirstJump.TrialsInternal
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

variable {o a h r e : Fn M}

theorem tenPC (u : Computes o a) : Computes o (fun i => ten (a i)) :=
  (shiftPC u (kon w)).add (shiftPC u (kon 1))

theorem gapPC (u : Computes o a) (v : Computes o h) (s : Computes o r) (t : Computes o e) :
    Check o (fun i => Gap (a i) (h i) (r i) (e i)) :=
  Check.le ((tenPC (shiftPC u t)).add (shiftPC (kon 1) (v.add t))) (tenPC (shiftPC s v))

/-- For each tag and j, the cut is the exterior of the strip together
with the sublevel S_j(x,y) below a/2^h. -/
def retains (G : Cuts M) (tag : N M) (x E : Real M) (k : Fn M) (y : Real M) :=
  ∀ n q a h r e, Gap a h r e → Above E k (cp n q) r e →
    ¬G (cp tag (cp (cp n q) (cp a h))) x y

def trial (i : N M) := cp (lo (lo (lo (hi i)))) (hi (lo (lo (hi i))))

def key (i : N M) :=
  cp (lo i) (cp (trial i) (cp (lo (hi (lo (hi i)))) (hi (hi (lo (hi i))))))

def obs (i : N M) :=
  cp (trial i) (cp (lo (hi (hi i))) (hi (hi (hi i))))

def evidence (tag : N M) (Z : N M → N M → Prop) (i t : N M) :=
  lo i = tag ∧
    Gap (lo (hi (lo (hi i)))) (hi (hi (lo (hi i)))) (lo (hi (hi i))) (hi (hi (hi i))) ∧
    Z (obs i) t

theorem evidencePC {Z : N M → N M → Prop} (u : Check o (fun i => Z (lo i) (hi i)))
    (tag : N M) : Check o (fun i => evidence tag Z (lo i) (hi i)) := by
  have j : Computes o (fun i => obs (lo i)) :=
    (ident.left.right.left.left.left.pair ident.left.right.left.left.right).pair
      (ident.left.right.right.left.pair ident.left.right.right.right)
  have t := u.pre (j.pair ident.right)
  simp only [lo_cp,hi_cp] at t
  exact (Check.eq ident.left.left (kon tag)).both
    ((gapPC ident.left.right.left.right.left ident.left.right.left.right.right
      ident.left.right.right.left ident.left.right.right.right).both t)

variable {G : Cuts M} {E : Real M} {k : Fn M}

theorem retained_iff {Z : N M → N M → Prop}
    (v : ∀ j a h, Above E k j a h ↔ ∃ t, Z (cp j (cp a h)) t)
    (tag : N M) (x y : Real M) :
    candidates (fun i => G (key i)) x (evidence tag Z) y ↔ retains G tag x E k y := by
  constructor
  · intro l n q a h r e g s
    obtain ⟨t,u⟩ := (v (cp n q) r e).mp s
    have z := l (cp tag (cp (cp (cp n q) (cp a h)) (cp r e)))
    simp only [evidence,obs,key,trial,lo_cp,hi_cp] at z
    exact z ⟨t,trivial,g,u⟩
  rintro l i ⟨t,q,g,u⟩
  change ¬G (key i) x y
  unfold key
  rw [q]
  exact l _ _ _ _ _ _ g ((v (trial i) (lo (hi (hi i))) (hi (hi (hi i)))).mpr ⟨t,u⟩)

theorem closed_trials (d : Defined G) (p : OpenCuts G) :
    ∃ K, ∀ x, TLe K x → ∀ (tag : N M) (f E : Real M) (s k : Fn M),
      Computes (bit f) s → Enumerates s E → Computes (bit f) k →
      ∃ a W, Computes (bit (join x f)) a ∧ Enumerates a W ∧
        ∀ y, ¬OpenAt W 0 y ↔ retains G tag x E k y := by
  have dg : Defined (fun i => G (key i)) := by
    intro Γ A i x z n u v
    exact d (n.lo.cp ((n.hi.lo.lo.lo.cp n.hi.lo.lo.hi).cp
      (n.hi.lo.hi.lo.cp n.hi.lo.hi.hi))) u v
  obtain ⟨K,hk⟩ := RecoveryInternal.effectively_closed dg (fun i => p (key i))
  refine ⟨K,fun x u tag f E s k hs he h => ?_⟩
  obtain ⟨Z,z,v⟩ := threshold hs he h
  obtain ⟨a,W,g,c,b⟩ := hk x u f (evidence tag Z) (evidencePC z tag)
  exact ⟨a,W,g,c,fun y => (b y).trans (retained_iff v _ _ _)⟩

end FirstJump.TrialsInternal
