import Edge.Null
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted LeastPredecessor.Internal
noncomputable section
namespace Edge
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {F H : Real M → Prop}
open Classical Computes
open FirstJump.Minima.Internal IU8114.Finite
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000

variable {D : N M → N M → Real M → Prop}

def lim (D : N M → N M → Real M → Prop) (Z : Real M) := ∀ n, ∃ t, D n t Z

def Weak (X Z : Real M) :=
  ∀ D, Stages X D → (∀ k, Thin (lim D) k) → ¬lim D Z

theorem limR (d : Stages X D) : Region M (lim D) := by
  intro Γ A x a
  apply IU823FO.D.allN
  apply IU823FO.D.exN
  exact CohenInternal.stageVarD d (Num.norm (IU823FO.V.last A)).up
    (Num.norm (IU823FO.V.last A.up)) a.up.up

def front (D : N M → N M → Real M → Prop) (n t : N M) (V : Real M) :=
  ∀ j, j < n → D j t V

theorem front_stages (d : Stages X D) : Stages X (front D) := by
  constructor
  · exact fun _ _ _ _ g a _ l => d.localAt _ _ _ _ g (a _ l)
  · exact fun _ _ _ b _ a _ l => d.grow _ _ _ b _ (a _ l)
  unfold front
  apply checkEvery _ ident.left
  exact d.check ident.right ident.left.right.left ident.left.right.right

theorem front_iff (d : Stages X D) : lim D Z ↔ lim (front D) Z := by
  constructor
  · intro a n
    apply IU823FO.D.ind (r:=fun n => ∃ t, front D n t Z) _ _ _ n
    · exact IU823FO.D.exN (CohenInternal.stageVarD (front_stages d)
        (Num.norm (IU823FO.V.root M)).up (Num.norm (IU823FO.V.last (base M))) (RV.const _))
    · exact ⟨0,fun j h => (lt0 j h).elim⟩
    rintro i ⟨t,g⟩
    obtain ⟨s,b⟩ := a i
    refine ⟨plus t s,fun j h => ?_⟩
    rcases ltS.mp h with rfl|r
    · exact d.grow _ _ _ (leQ _ _) _ b
    exact d.grow _ _ _ (leP _ _) _ (g _ r)
  intro a j
  obtain ⟨s,b⟩ := a (S j)
  exact ⟨s,b j (next _)⟩

theorem front_cheap (ad : AD M) (d : Stages X D) (z : ∀ k, Thin (lim D) k) (k : N M) :
    ∃ n, Thin (fun V => ∃ t, front D n t V) k := by
  let A n V := ¬(∃ t, front D n t V) ∨ lim D V
  have u := front_stages d
  have v : ChoiceDef M A := by
    intro Γ C i x a b
    exact (IU823FO.D.exN (CohenInternal.stageVarD u a.up (Num.norm (IU823FO.V.last C)) b.up)).neg.or
      (limR d b)
  have m : nested A := by
    intro i j l V h
    exact h.elim (fun p => .inl fun ⟨t,c⟩ => p ⟨t,fun j b => c j (tll b l)⟩) Or.inr
  have c (V) : ∃ n, A n V := by
    by_cases a : lim D V
    · exact ⟨0,.inr a⟩
    obtain ⟨n,b⟩ := Classical.not_forall.mp (mt (front_iff d).mpr a)
    exact ⟨n,.inl b⟩
  obtain ⟨n,p⟩ := eventual_all ad v m c (S k)
  refine ⟨n,(p.either (z (S k))).sub ?_⟩
  intro V a
  by_cases b : lim D V
  · exact .inr b
  exact .inl fun h => (h.resolve_right b) a

def cheap (D : N M → N M → Real M → Prop) (n k : N M) :=
  ∀ t, stretch (size (D n t) t) (S k) ≤ pow t

theorem cheapPC (d : Stages X D) : Check (bit (jump X)) (fun i => cheap D (hi i) (lo i)) := by
  let W i t := ¬stretch (size (D (hi i) t) t) (S (lo i)) ≤ pow t
  have c : Computes (bit X) (fun i => size (D (hi (lo i)) (hi i)) (hi i)) := by
    apply sizePC (P:=fun i => D (hi (lo i)) (hi i)) ident.right (fun _ => d.localAt _ _)
    exact d.check ident.left.left.right ident.left.right ident.right
  have v : Check (bit X) (fun i => W (lo i) (hi i)) :=
    (Check.le (shiftPC c ident.left.left.succ) (shiftPC (kon 1) ident.right)).neg
  apply (jump_query (P:=W) v).neg.congr
  intro i
  simp only [W,cheap,not_exists,not_not]

theorem raiseStages (l : TLe X Y) (d : Stages X D) : Stages Y D :=
  ⟨d.localAt,d.grow,Computes.trans l (d.check ident.left ident.right.left ident.right.right)⟩

theorem jump_weak (ad : AD M) (h : MartinLof (jump X) V) : Weak X V := by
  intro D d z a
  have b := front_stages d
  have v (k) : ∃ n, cheap (front D) n k := by
    obtain ⟨n,p⟩ := front_cheap ad d z (S k)
    refine ⟨n,fun t => clopen_price ?_ (b.localAt _ _) (p.sub fun _ r => ⟨t,r⟩)⟩
    exact checked_region (b.localAt _ _) (b.check (kon _) (kon _) ident)
  obtain ⟨f,q,p⟩ := choose_check (P:=fun k n => cheap (front D) n k) (cheapPC b) v
  have r : Stages (jump X) (fun j => front D (f j)) :=
    ⟨fun _ => b.localAt _,fun _ => b.grow _,
      (raiseStages (le_jump _) b).check (q.ap ident.left) ident.right.left ident.right.right⟩
  obtain ⟨j,u⟩ := r.pass p h
  obtain ⟨t,s⟩ := (front_iff d).mp a (f j)
  exact u t s

end Edge
