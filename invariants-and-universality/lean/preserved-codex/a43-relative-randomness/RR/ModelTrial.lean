import RR.ModelStrictDegree
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Representation
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {X r s : Real M} {i m n y w t : N M} {p q : Op M} {f g h : Fn M}

def trial (p : Op M) (i n : N M) (r : Real M) :=
  ∃ w, w < n ∧ Fires p (Listing.graph r) i w ∧ short (p.need (cp i w)) n

theorem trialPC (p : Op M) (a : Computes (Null M) f) (b : Computes (Null M) g)
    (c : Computes (Null M) h) :
    Check (Null M) (fun z => trial p (f z) (g z) (sample (h z))) := by
  apply checkSome _ b
  have e := (a.ap ident.left).pair ident.right
  have d := p.asks.ap e
  apply Check.both
  · apply (p.test.pre e).both
    apply checkEvery _ d.left
    have t := (d.ap ident.left).look ident.right
    exact (Check.eq (samplePC (c.ap ident.left.left) t.left) t.right).congr
      (fun _ => (graph_spec _ _).symm)
  apply checkEvery _ d.left
  exact Check.lt ((d.ap ident.left).look ident.right) (b.ap ident.left.left)

theorem trial_transfer (v : trial p i m r) (e : Agree r s m) (u : m ≤ n) :
    trial p i n s := by
  obtain ⟨w,l,⟨a,b⟩,y⟩ := v
  refine ⟨w,tll l u,⟨a,fun j h => ?_⟩,fun j h => tll (y j h) u⟩
  rw [graph_spec,← e _ (llt (lo_le _) (y j h)),← graph_spec]
  exact b j h

theorem trial_iff (p : Op M) (i : N M) (r : Real M) :
    Hits p (Listing.graph r) i ↔ ∃ n, trial p i n r := by
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨m,u⟩ := finite_bound (f:=look (p.need (cp i w))) (graph_exists (by fw)) (lo (p.need (cp i w)))
    exact ⟨S (plus w m),w,ltS.mpr (leP _ _),h,fun _ y => ltS.mpr (ll (u _ y) (leQ _ _))⟩
  exact fun ⟨_,w,_,h,_⟩ => ⟨w,h⟩

/-- Positive reports may use any earlier successful prefix. This keeps
the positive side increasing even on incomplete graph oracles. -/
def ballot (p : Op M) : Op M where
  live z :=
    let y := hi z
    let i := lo (lo z)
    let n := lo (hi (lo z))
    if hi (hi (lo z)) = 0 then lo y ≤ n ∧ trial p i (lo y) (sample y)
    else lo y = n ∧ ¬trial p i (lo y) (sample y)
  need z := queries (hi z)
  test := by
    have v := trialPC p ident.left.left ident.right.left ident.right
    exact Finite.selectPC (Check.eq ident.left.right.right (kon 0))
      ((Check.le ident.right.left ident.left.right.left).both v)
      ((Check.eq ident.right.left ident.left.right.left).both v.neg)
  asks := queriesPC ident.right

def vote (p : Op M) (X : Real M) (i n b : N M) := Hits (ballot p) X (cp i (cp n b))

theorem vote_grows (h : vote p X i m 0) (l : m ≤ n) : vote p X i n 0 := by
  simp only [vote,Hits,Fires,ballot,lo_cp,hi_cp,ite_true] at h ⊢
  obtain ⟨w,⟨t,a⟩,b⟩ := h
  exact ⟨w,⟨ll t l,a⟩,b⟩

theorem vote_graph (p : Op M) (r : Real M) (i n : N M) :
    (vote p (Listing.graph r) i n 0 ↔ trial p i n r) ∧
    (vote p (Listing.graph r) i n 1 ↔ ¬trial p i n r) := by
  simp only [vote,Hits,Fires,ballot,lo_cp,hi_cp,queries_spec,ite_true,ite_eq_right nz]
  have a : lo (Cyl r n) = n := by rw [Cyl,lo_tab]
  have d : Agree r (sample (Cyl r n)) n := agreeCyl (sample_mem _)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨w,⟨l,v⟩,y⟩
    exact trial_transfer v (fun i h => (sample_mem _ _ h).trans (y _ h).symm) l
  · intro v
    exact ⟨_,⟨.inl a,by rw [a]; exact trial_transfer v d (refl _)⟩,own r n⟩
  · rintro ⟨w,⟨l,v⟩,y⟩ g
    subst n
    exact v (trial_transfer g (fun i h => (y _ h).trans (sample_mem _ _ h).symm) (refl _))
  intro v
  refine ⟨_,⟨a,?_⟩,own r n⟩
  rw [a]
  exact fun g => v (trial_transfer g (fun i h => (d i h).symm) (refl _))

end RR.Internal.Representation
