import RR.ModelSeparation
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Representation
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {R E : Real M} {i n t m k b : N M} {g : Real M → Real M} {p q : Op M}
variable {f h : Fn M}

/-- Fixed finite parameters for refining arbitrary positive opens.
Every field is obtained from the literal positive recovery event. -/
structure Frame (M : Model.{u}) where
  θ : Op M
  ψ : Op M
  depth : N M
  mask : N M
  scale : N M
  bound : N M

def refineWith (a : Frame M) := refineOp a.θ a.ψ a.depth a.mask a.scale a.bound
def Good (a : Frame M) (R : Real M) := ∀ p, splits R p (refineWith a p)

theorem frame (ad : AD M) (h : Field (fun x => (g x).v))
    (v : Positive (fun x => ¬AllOpen E x ∧ Recovers g R x)) :
    ∃ a, Good a R := by
  obtain ⟨k,y⟩ := v
  obtain ⟨e,p⟩ := fixed_positive ad h y
  obtain ⟨U,b,m,l⟩ := envelope (P:=Fixed g R E e) (fun x => fixedD h R E (Num.const e) x) p
  obtain ⟨t,u⟩ := conditioning_mask U m
  exact ⟨⟨indexed (lo e),indexed (hi e),m,t,_,b⟩,
    split_lemma _ _ l u (fun x s => ⟨join x (g x),s.2⟩)⟩

def query (i s n z : N M) := cp (cp i s) (cp n z)

def prior (i s n : N M) := tab n (fun j => query i s j 1)

theorem priorPC {o : Fn M} (a : Computes (Null M) f) (b : Computes (Null M) h)
    (z : Computes (Null M) o) : Computes (Null M) (fun j => prior (f j) (h j) (o j)) :=
  Computes.tab (r:=fun z t => query (f z) (h z) t 1) z
    (((a.pair b).ap ident.left).pair (ident.right.pair (kon 1)))

theorem prior_spec (R : Real M) (i s n : N M) :
    Shows (prior i s n) R ↔ ∀ j, j < n → bit R (query i s j 1) = 1 := by
  have v : Inside (fun j => query i s j 1) := graph_exists (by unfold query; fw)
  unfold prior Shows
  rw [lo_tab]
  exact forall_congr' fun j => forall_congr' fun l => by rw [look_tab v l]

def race (M : Model.{u}) : Op M where
  live z := z = z
  need z :=
    let i := lo (lo z)
    let n := hi z
    if hi (lo z) = 0 then extra (prior i 1 n) (query i 0 n 0)
    else extra (prior i 0 (S n)) (query i 1 n 0)
  test := Check.eq ident ident
  asks := ident.left.right.ifz
    (extraPC (priorPC ident.left.left (kon 1) ident.right)
      ((ident.left.left.pair (kon 0)).pair (ident.right.pair (kon 0))))
    (extraPC (priorPC ident.left.left (kon 0) ident.right.succ)
      ((ident.left.left.pair (kon 1)).pair (ident.right.pair (kon 0))))

def midpoint (a : Frame M) (p : Op M) := OpenMass.chain (race M) (refineWith a p)

theorem mid_spec (a : Frame M) (p : Op M) (R : Real M) (i : N M) :
    let u := refineWith a p
    (Hits (midpoint a p) R (cp i 0) ↔
      ∃ n, (∀ j, j < n → Hits u R (query i 1 j 1)) ∧ Hits u R (query i 0 n 0)) ∧
    (Hits (midpoint a p) R (cp i 1) ↔
      ∃ n, (∀ j, j < S n → Hits u R (query i 0 j 1)) ∧ Hits u R (query i 1 n 0)) := by
  have e (j) : Hits (midpoint a p) R j ↔ Hits (race M) (Listing.run (refineWith a p) R) j := by
    rw [← listed,midpoint,OpenMass.chain_run,listed]
  rw [e,e]
  simp only [Hits,Fires,race,lo_cp,hi_cp,ite_true,ite_eq_right nz,extra_spec,
    prior_spec,true_and,listed,and_self]

/-- A pair covering the target admits disjoint open insertions.
Both implications are uniform in the original pair index. -/
theorem inserted {a : Frame M} (u : Good a R) (p : Op M) (i : N M)
    (c : Hits p R (cp i 0) ∨ Hits p R (cp i 1)) :
    let q := midpoint a p
    (Hits q R (cp i 0) → ¬Hits q R (cp i 1)) ∧
    (Hits q R (cp i 0) ∨ Hits p R (cp i 1)) ∧
    (Hits p R (cp i 0) ∨ Hits q R (cp i 1)) := by
  have l := u p (cp i 0)
  have r := u p (cp i 1)
  have s := mid_spec a p R i
  refine ⟨?_,Classical.or_iff_not_imp_right.mpr ?_,Classical.or_iff_not_imp_left.mpr ?_⟩
  · intro x y
    obtain ⟨m,h,b⟩ := s.1.mp x
    obtain ⟨n,t,v⟩ := s.2.mp y
    rcases total m n with e|e
    · exact (l.2 _).1 b (t _ (ltS.mpr e))
    exact (r.2 _).1 v (h _ e)
  · intro z
    obtain ⟨n,t⟩ := l.1.mp (c.resolve_right z)
    exact s.1.mpr ⟨_,fun _ _ => (r.2 _).2 z,t⟩
  intro z
  obtain ⟨n,t⟩ := r.1.mp (c.resolve_left z)
  exact s.2.mpr ⟨_,fun _ _ => (l.2 _).2 z,t⟩

end RR.Internal.Representation
