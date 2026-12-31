import CohenInternal.Separate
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
variable {F : Real M → N M → Prop}

/-- A component index encodes the requested word as its first projection.
The index bounds the witness for L. Larger auxiliary data can be paired
into the second projection. -/
def component (e d : N M) (V : Real M) (F : Real M → N M → Prop)
    (l i : N M) (z : Real M) :=
  ∃ B, Runs e (join V z) B ∧ F B (lo i) ∧
    tailSmall e d V B (sample (lo i)) l (lo (lo i)) i ∧
    ∃ h, trial d V (sample (lo i)) (lo (lo i)) h z

def resolves (e d : N M) (V : Real M) (P : N M → N M → Real M → Prop)
    (l k i t : N M) (x : Real M) :=
  P i t x ∨ ∃ B, small e d V B (sample (lo i)) l k (lo (lo i)) ∧
    both e d V B (sample (lo i)) k (lo (lo i)) t x

theorem smallD (e d : N M) (V : Real M) (l k : N M) (b : RV C X) (w : Num C I) :
    D C (fun z => small e d V (X z) (sample (I z)) l k (lo (I z))) := by
  have a : Check (bit (join V (Listing.blank M))) (fun i =>
      smallStep e d V (sample (lo i)) (sample (lo (hi i))) l k (lo (lo (hi i)))
        (lo (hi (hi i))) (hi (hi (hi i)))) :=
    smallStepPC _ _ (Digits.fixed (join_l _ _)) (Digits.word ident.left)
      (Digits.word ident.right.left) (kon _) (kon _) ident.right.left.left
      ident.right.right.left ident.right.right.right
  apply D.allN;apply D.exN
  let t := (Num.norm (IU823FO.V.last C)).up
  let h := Num.norm (IU823FO.V.last C.up)
  have v := a.localPred ((cylD b.up.up (Num.const k)).cp (w.up.up.cp (t.cp h)))
  apply v.congr
  intro z
  simp only [lo_cp,hi_cp,smallStep]
  have eq (B : Real M) : trial e V (sample (Cyl B k)) k (asN M z.2) =
      trial e V B k (asN M z.2) := by
    funext r
    exact propext ⟨fun q => writes.change q (flip (sample_agrees _ _)),
      fun q => writes.change q (sample_agrees _ _)⟩
  have eq' (B : Real M) (G : Real M) (j t : N M) :
      both e d V (sample (Cyl B k)) G k j t = both e d V B G k j t := by
    funext r
    exact propext ⟨fun q => ⟨writes.change q.1 (flip (sample_agrees _ _)),q.2⟩,
      fun q => ⟨writes.change q.1 (sample_agrees _ _),q.2⟩⟩
  rw [eq,eq']

theorem resolvesD (u : Stages A P) (e d : N M) (V : Real M) (l k : N M)
    (i : Num C I) (t : Num C T) (x : RV C X) :
    D C (fun z => resolves e d V P l k (I z) (T z) (X z)) := by
  apply D.or (stageVarD u i t x)
  apply D.exR
  let b := RV.view (IU823FO.V.last C)
  exact (smallD _ _ _ _ _ b i.lo.up).and
    ((LeastPredecessor.Internal.trialD (Num.const _) (RV.const _) b (Num.const _) t.up x.up).and
    (LeastPredecessor.Internal.trialD (Num.const _) (RV.const _) (sampleD i.lo.up) i.lo.lo.up t.up x.up))

theorem resolves.grow (u : Stages A P) (g : resolves e d V P l k i t x)
    (a : t ≤ h) : resolves e d V P l k i h x := by
  rcases g with g|⟨B,b,y,z⟩
  · exact .inl (u.grow _ _ _ a _ g)
  exact .inr ⟨B,b,writes.grow y a,writes.grow z a⟩

theorem resolve_one (u : Stages A P)
    (v : ∀ i z, closedRow P i z → component e d V F l i z) (i k : N M) (a : i ≤ k) :
    ∃ t, ∀ x, resolves e d V P l k i t x := by
  apply bounded_stage (P:=resolves e d V P l k i)
  · exact fun t x => resolvesD u _ _ _ _ _ (Num.const _) t x
  · rintro t x y q (b|⟨B,w,r⟩)
    · exact .inl (u.localAt _ _ _ _ q b)
    exact .inr ⟨B,w,bothL _ _ _ _ _ _ _ _ _ _ q r⟩
  · exact fun _ _ h _ g => resolves.grow u g h
  intro x
  by_cases g : ∃ t, P i t x
  · obtain ⟨t,b⟩ := g
    exact ⟨t,.inl b⟩
  obtain ⟨B,p,_,w,h,z⟩ := v i x (fun t b => g ⟨t,b⟩)
  obtain ⟨t,b⟩ := Runs.prefix p k
  exact ⟨plus t h,.inr ⟨B,w k a,b.grow (leP _ _),writes.grow z (leQ _ _)⟩⟩

def remaining (P : N M → N M → Real M → Prop) (n t : N M) (x : Real M) :=
  ∃ i, i < n ∧ ¬P i t x

theorem remainingR (u : Stages A P) (n t : N M) : Region M (remaining P n t) := by
  intro Γ C X x
  apply D.exN
  let i := Num.norm (IU823FO.V.last C)
  exact (i.lt (Num.const _)).and (stageVarD u i (Num.const _) x.up).neg

theorem remainingL (u : Stages A P) (n t : N M) : Local t (remaining P n t) := by
  rintro x y a ⟨i,r,p⟩
  exact ⟨i,r,fun g => p (u.localAt _ _ _ _ (flip a) g)⟩

theorem closed_price (u : Stages A P) (f : single F)
    (v : ∀ i z, closedRow P i z → component e d V F l i z) (n : N M) :
    ∃ t, stretch (size (remaining P n t) t) l ≤ pow t := by
  have a : compatible e V F P := by
    intro i z b
    obtain ⟨B,p,q,_⟩ := v i z b
    exact ⟨B,p,q⟩
  obtain ⟨k,g,r⟩ := separate_batch u a f n
  let T (i t : N M) := i < n → ∀ z, resolves e d V P l k i t z
  have p : SeqDef M T := by
    intro Γ C I J i t
    apply D.imp (i.lt (Num.const _))
    apply D.allR
    exact resolvesD u _ _ _ _ _ i.up t.up (RV.view (IU823FO.V.last C))
  have b (i) : ∃ t, T i t := by
    by_cases hi : i < n
    · obtain ⟨t,w⟩ := resolve_one u v i k (le_of_lt (tll hi g))
      exact ⟨t,fun _ => w⟩
    exact ⟨0,fun h => (hi h).elim⟩
  obtain ⟨t,w⟩ := batch_bound p (fun _ _ _ h m i z => resolves.grow u (m i z) h) b n
  let h := plus k t
  refine ⟨h,requests_price (A:=chosen e V P n k h) (e:=e) (d:=d) (V:=V) (k:=k)
    (remainingR u n h) (remainingL u n h) ?_ ?_⟩
  · rintro z ⟨i,b,p⟩
    rcases resolves.grow u (w i b b z) (leQ k t) with q|⟨B,q,s⟩
    · exact (p q).elim
    exact ⟨B,lo i,⟨i,z,b,p,s.1,rfl⟩,q,s⟩
  exact fun _ _ _ _ => chosen_unique u r (leP _ _)

end CohenInternal
