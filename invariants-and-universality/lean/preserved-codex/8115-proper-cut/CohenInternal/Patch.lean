import CohenInternal.Cover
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

def accepted (P : N M → N M → Real M → Prop) (n i : N M) (z : Real M) :=
  ∀ r, ∃ t, P (cp n (cp i r)) t z

def address (m r : N M) := cp (lo m) (cp (lo (hi (hi m))) r)

def late (f : Fn M) (m r : N M) := plus (f (address m r)) (hi (hi (hi m)))

def rejected (P : N M → N M → Real M → Prop) (f : Fn M) (m t : N M) (z : Real M) :=
  ¬ (lo (hi m) = lo (lo (hi (hi m))) ∧
    ¬ ∃ r, r < t ∧ late f m r ≤ t ∧ ¬P (address m r) (late f m r) z)

theorem rejected_stages (u : Stages y P) (v : Computes (bit (jump y)) f) :
    Stages (jump y) (rejected P f) := by
  constructor
  · intro m t x y g b a
    apply b
    refine ⟨a.1,?_⟩
    rintro ⟨r,h,q,z⟩
    exact a.2 ⟨r,h,q,fun p => z (u.localAt _ _ _ _ (flip (g.mono q)) p)⟩
  · intro m t h g x b a
    apply b
    exact ⟨a.1,fun ⟨r,i,j,q⟩ => a.2 ⟨r,tll i g,ll j g,q⟩⟩
  have q : Stages (jump y) P := ⟨u.localAt,u.grow,Computes.trans (le_jump y) u.program⟩
  have p : Computes (bit (jump y)) (fun i => address (lo (lo i)) (hi i)) :=
    ident.left.left.left.pair (ident.left.left.right.right.left.pair ident.right)
  have r := (v.ap p).add ident.left.left.right.right.right
  unfold rejected
  apply Check.neg
  apply Check.both (Check.eq ident.left.right.left ident.left.right.right.left.left)
  apply Check.neg
  apply checkSome _ ident.right.left
  exact (Check.le r ident.left.right.left).both (q.check p r ident.left.right.right).neg

theorem accepted_patch (u : Stages y P) :
    ∃ f, Computes (bit (jump y)) f ∧ ∀ s, MartinLof (jump y) s →
      ∀ n i, accepted P n i s → ∃ j, closedRow (sectionAt (rejected P f) n) j s := by
  obtain ⟨f,q,g⟩ := deadlines u
  refine ⟨f,q,?_⟩
  intro s v n i a
  obtain ⟨m,p⟩ := g _ v
  have d : SeqDef M (fun r t => P (cp n (cp i r)) t s) :=
    fun r t => stageVarD u ((Num.const _).cp ((Num.const _).cp r)) t (RV.const _)
  obtain ⟨h,b⟩ := batch_bound (F:=fun r t => P (cp n (cp i r)) t s) d (fun _ _ _ l => u.grow _ _ _ l _) a m
  refine ⟨cp (lo i) (cp i h),?_⟩
  intro t c
  apply c
  simp only [lo_cp,hi_cp,late,address]
  refine ⟨trivial,?_⟩
  rintro ⟨r,_,_,w⟩
  apply w
  rcases total m r with l|l
  · exact u.grow _ _ _ (leP _ _) _ (p _ (ll (ll l (cpR i r)) (cpR n _)) (a r))
  exact u.grow _ _ _ (leQ _ _) _ (b r l)

theorem patch_sound (a : closedRow (sectionAt (rejected P f) n) i x) :
    lo i = lo (lo (hi i)) ∧ accepted P n (lo (hi i)) x := by
  have g (t) := not_not.mp (show ¬rejected P f (cp n i) t x from a t)
  simp only [lo_cp,hi_cp,late,address] at g
  refine ⟨(g 0).1,fun r => ?_⟩
  let q := plus (f (cp n (cp (lo (hi i)) r))) (hi (hi i))
  exact ⟨q,not_not.mp fun w => (g (plus (S r) q)).2
    ⟨r,tll (next _) (leP _ _),leQ _ _,w⟩⟩

theorem component.raise {F : Real M → N M → Prop} (q : component e d V F l i x)
    (b : i ≤ j) (a : lo j = lo i) : component e d V F l j x := by
  obtain ⟨B,p,r,w,g⟩ := q
  unfold component
  rw [a]
  exact ⟨B,p,r,fun k u => w k (ll b u),g⟩

theorem patch_component {F : Real M → N M → Prop} (q : ∀ i z, accepted P n i z →
    component e d V F l i z) (a : closedRow (sectionAt (rejected P f) n) i x) :
    component e d V F l i x := by
  obtain ⟨r,h⟩ := patch_sound a
  exact (q _ _ h).raise (ll (lo_le _) (hi_bound _)) r

end CohenInternal
