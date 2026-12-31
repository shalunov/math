import CohenInternal.Reverse
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace CohenInternal
open LeastPredecessor.Internal
open Classical Computes RR.Internal FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {Γ : Type u} {C : Ctx M Γ} {o a b c f : Fn M}
variable {x y A B U V W r s K G : Real M} {i j k l n m d w v h t q : N M}
open IU8114.Finite

variable {P : N M → N M → Real M → Prop} {e : N M}
variable {X Y Z : Γ → Real M} {I J K₀ H L Q T : Γ → N M} {p : N M}

def testId (n p r : N M) := cp n (cp (lo p) (cp (hi p) r))

def passes (P : N M → N M → Real M → Prop) (n : N M) (B : Real M) (p : N M) :=
  ∀ r, ∃ t, P (testId n p r) t B

def chooseFirst (P : N M → N M → Real M → Prop) (n : N M) (B : Real M) (w : N M) :=
  ∃ p, Machine.Smallest (passes P n B) p ∧ lo p = w

theorem passesD (u : Stages y P) (n : N M) (B : Real M) : LocalPred M (passes P n B) := by
  intro Γ C I p
  apply D.allN;apply D.exN
  let r := (Num.norm (IU823FO.V.last C)).up
  exact stageVarD u ((Num.const _).cp (p.lo.up.up.cp (p.hi.up.up.cp r)))
    (Num.norm (IU823FO.V.last _)) (RV.const _)

theorem chooseFirst.single (P : N M → N M → Real M → Prop) (n : N M) :
    single (chooseFirst P n) := by
  rintro B w v ⟨p,g,rfl⟩ ⟨q,h,rfl⟩
  rw [g.eq h]

theorem chosen_passes (r : chooseFirst P n B w) : picked P n B w := by
  obtain ⟨p,g,rfl⟩ := r
  exact ⟨hi p,g.1⟩

theorem first_exists (u : Stages y P) (r : picked P n B w) : ∃ v, chooseFirst P n B v := by
  obtain ⟨a,g⟩ := r
  have h : passes P n B (cp w a) := by simpa only [passes,testId,lo_cp,hi_cp] using g
  obtain ⟨p,f⟩ := Machine.least (P:=passes P n B)
    ((passesD u n B) (Num.norm (IU823FO.V.root M))) ⟨_,h⟩
  exact ⟨lo p,p,f,rfl⟩

def refutes (P : N M → N M → Real M → Prop) (n : N M) (B : Real M) (i r : N M) :=
  ∀ t, ¬ P (testId n i r) t B

theorem refutesD (u : Stages y P) (n : N M) (B : Real M) :
    SeqDef M (refutes P n B) := by
  intro Γ C I J i r
  apply D.allN
  exact (stageVarD u ((Num.const _).cp (i.lo.up.cp (i.hi.up.cp r.up)))
    (Num.norm (IU823FO.V.last _)) (RV.const _)).neg

theorem reject_table (u : Stages y P) (a : Machine.Smallest (passes P n B) p) :
    ∃ b, ∀ i, i < p → refutes P n B i (look b i) := by
  let f (i : N M) := minim (refutes P n B i)
  have h : Inside f := by
    apply graph_exists
    apply minD (P:=fun z => refutes P n B (asN M z))
    exact refutesD u _ _ (Num.norm (IU823FO.V.root M)).up (Num.norm (IU823FO.V.last _))
  refine ⟨tab p f,?_⟩
  intro i l
  rw [look_tab h l]
  have e : ∃ r, refutes P n B i r := by simpa [passes,refutes] using a.2 i l
  have m : LocalPred M (refutes P n B i) := fun t => refutesD u _ _ (Num.const _) t
  exact (min_spec m e).1

def winner (P : N M → N M → Real M → Prop) (m t : N M) (z : Real M) :=
  let n := lo m
  let w := lo (hi m)
  let p := lo (lo (hi (hi m)))
  let b := hi (lo (hi (hi m)))
  let r := hi (hi (hi m))
  lo p = w ∧ r ≤ t ∧ P (testId n p r) t z ∧
    ∀ i, i < p → ¬P (testId n i (look b i)) r z

theorem winner_stages (u : Stages y P) : Stages y (winner P) := by
  constructor
  · rintro m t x z a ⟨e,r,b,f⟩
    exact ⟨e,r,u.localAt _ _ _ _ a b,fun i h v => f i h (u.localAt _ _ _ _ (flip (a.mono r)) v)⟩
  · rintro m t h g x ⟨e,r,b,f⟩
    exact ⟨e,ll r g,u.grow _ _ _ g _ b,f⟩
  let m := (@ident M (bit y)).left
  let n := m.left
  let w := m.right.left
  let p := m.right.right.left.left
  let b := m.right.right.left.right
  let r := m.right.right.right
  let z := (@ident M (bit y)).right.right
  apply Check.both (Check.eq p.left w)
  apply Check.both (Check.le r ident.right.left)
  apply Check.both (u.check (n.pair (p.left.pair (p.right.pair r))) ident.right.left z)
  apply checkEvery _ p
  exact (u.check ((n.ap ident.left).pair (ident.right.left.pair
    (ident.right.right.pair ((b.ap ident.left).look ident.right))))
    (r.ap ident.left) (z.ap ident.left)).neg

theorem winner_iff (u : Stages y P) (n : N M) (B : Real M) (w : N M) :
    picked (winner P) n B w ↔ chooseFirst P n B w := by
  constructor
  · rintro ⟨b,h⟩
    simp only [winner,lo_cp,hi_cp] at h
    refine ⟨lo b,⟨?_,?_⟩,(h 0).choose_spec.1⟩
    · intro r
      obtain ⟨t,_,_,q,_⟩ := h r
      exact ⟨t,q⟩
    intro i l g
    obtain ⟨t,a⟩ := g (look (hi b) i)
    exact (h t).choose_spec.2.2.2 i l a
  rintro ⟨p,a,rfl⟩
  obtain ⟨b,h⟩ := reject_table u a
  refine ⟨cp p b,?_⟩
  intro r
  obtain ⟨t,q⟩ := a.1 r
  refine ⟨plus r t,?_⟩
  simp only [winner,lo_cp,hi_cp]
  exact ⟨trivial,leP _ _,u.grow _ _ _ (leQ _ _) _ q,fun i l => h i l _⟩

end CohenInternal
