import RR.ModelColumnMass

/-! Choose the first successful enumeration rule on a graph input.
A single positive word describes the full finite transcript, including
negative replies used to reject earlier candidates. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Rounding
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart OpenMass
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M} {x : Γ → Real M}
variable {r s a b B : Real M} {c d n m u v w z : N M} {p q : Op M} {f g h : Fn M}

def tag (n t : N M) := cp (cp n (lo t)) (hi t)
def passes (p : Op M) (x : Real M) (n t : N M) :=
  Fires p (Listing.graph x) (cp n (lo t)) (hi t)
def covers (p : Op M) (n t m : N M) :=
  ∀ j, j < lo (p.need (tag n t)) → lo (look (p.need (tag n t)) j) < m

theorem passPC (p : Op M) (a : Computes (Null M) f) (b : Computes (Null M) g)
    (c : Computes (Null M) h) :
    Check (Null M) (fun i => passes p (sample (f i)) (g i) (h i)) := by
  have t := (b.pair c.left).pair c.right
  have w := p.asks.ap t
  apply (p.test.pre t).both
  apply checkEvery _ w.left
  have j := (w.ap ident.left).look ident.right
  exact (Check.eq (samplePC (a.ap ident.left) j.left) j.right).congr
    (fun _ => (graph_spec _ _).symm)

theorem coverPC (p : Op M) (a : Computes (Null M) f) (b : Computes (Null M) g)
    (c : Computes (Null M) h) :
    Check (Null M) (fun i => covers p (f i) (g i) (h i)) := by
  have w := p.asks.ap ((a.pair b.left).pair b.right)
  apply checkEvery _ w.left
  exact Check.lt ((w.ap ident.left).look ident.right).left (c.ap ident.left)

theorem pass_local (d : Agree r s m) (v : covers p n u m) :
    passes p r n u ↔ passes p s n u := by
  unfold passes Fires Shows
  apply and_congr_right
  intro _
  apply forall_congr'
  intro j
  apply forall_congr'
  intro l
  unfold covers tag at v
  rw [graph_spec,graph_spec,d _ (v j l)]

theorem cover_bound (p : Op M) (n u : N M) :
    ∃ m, ∀ t, t < S u → covers p n t m := by
  let f := fun t => p.need (tag n t)
  have a : Computes (Null M) f := p.asks.ap (((kon n).pair ident.left).pair ident.right)
  obtain ⟨b,l⟩ := finite_bound a.left.1 (S u)
  have d := ((a.ap ident.left).look ident.right).left.1
  obtain ⟨k,z⟩ := finite_bound d (S (cp (S u) b))
  refine ⟨S k,fun t h j y => ltS.mpr ?_⟩
  have s := z (cp t j) (ltS.mpr (cpMono (.inr h) (ll (.inr y) (l t h))))
  simpa only [lo_cp,hi_cp] using s

def first (p : Op M) : Op M where
  live z :=
    let n := lo (lo z)
    let k := hi (lo z)
    let t := lo (hi z)
    let v := hi (hi z)
    lo t = k ∧ (∀ r, r < S t → covers p n r (lo v)) ∧ passes p (sample v) n t ∧
      ∀ r, r < t → ¬passes p (sample v) n r
  need z := queries (hi (hi z))
  test := by
    have n := ident (o:=Null M) |>.left.left
    have t := ident (o:=Null M) |>.right.left
    have v := ident (o:=Null M) |>.right.right
    exact (Check.eq t.left ident.left.right).both
      ((checkEvery (T:=fun i r => covers p (lo (lo i)) r (lo (hi (hi i))))
        (coverPC p (n.ap ident.left) ident.right (v.left.ap ident.left)) t.succ).both
        ((passPC p v n t).both
          (checkEvery (T:=fun i r => ¬passes p (sample (hi (hi i))) (lo (lo i)) r)
            (passPC p (v.ap ident.left) (n.ap ident.left) ident.right).neg t)))
  asks := queriesPC ident.right.right

theorem first_spec (p : Op M) (x : Real M) (n k : N M) :
    Hits (first p) (Listing.graph x) (cp n k) ↔
      ∃ t, lo t = k ∧ IU823FO.Machine.Smallest (passes p x n) t := by
  simp only [Hits,Fires,first,lo_cp,hi_cp,queries_spec]
  constructor
  · rintro ⟨w,⟨a,c,d,u⟩,g⟩
    have l := (sample_mem _).same g
    exact ⟨_,a,(pass_local l (c _ (next _))).mp d,fun i h b =>
      u _ h ((pass_local l (c i (trans h (next _)))).mpr b)⟩
  rintro ⟨t,rfl,h,y⟩
  obtain ⟨m,e⟩ := Rounding.cover_bound p n t
  refine ⟨cp t (Cyl x m),?_⟩
  have l := agreeCyl (sample_mem (Cyl x m))
  simp only [lo_cp,hi_cp,show lo (Cyl x m) = m from lo_tab _ _]
  exact ⟨⟨trivial,e,(pass_local l (e _ (next _))).mp h,fun i a b =>
    y _ a ((pass_local l (e _ (trans a (next _)))).mpr b)⟩,own _ _⟩

theorem choose_rule (p : Op M) (x : Real M) (n : N M)
    (u : ∃ k, Hits p (Listing.graph x) (cp n k)) :
    ∃ k, Hits (first p) (Listing.graph x) (cp n k) ∧
      (∀ j, Hits (first p) (Listing.graph x) (cp n j) → j = k) ∧
      Hits p (Listing.graph x) (cp n k) := by
  obtain ⟨k,w,d⟩ := u
  have z : ∃ t, passes p x n t := ⟨cp k w,by simpa only [passes,lo_cp,hi_cp] using d⟩
  let i := Num.norm (V.root M)
  obtain ⟨t,a⟩ := IU823FO.Machine.least (P:=passes p x n)
    (firesD p (RV.const _) ((Num.const n).cp i.lo) i.hi) z
  refine ⟨lo t,(first_spec _ _ _ _).mpr ⟨t,rfl,a⟩,?_,hi t,a.1⟩
  intro j h
  obtain ⟨s,rfl,b⟩ := (first_spec _ _ _ _).mp h
  rw [b.eq a]

end RR.Internal.Rounding
