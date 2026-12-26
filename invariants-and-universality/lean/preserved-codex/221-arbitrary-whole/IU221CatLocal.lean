import IU221Stability
open IU16410 IU823FO IU821FO IU222FO
noncomputable section
namespace IU221FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}
variable {I e a Y F H : M.obj}


theorem rising {f : Fn M} (h : Inside f) (g : ∀ n, f n < f (S n)) (n : N M) :
    n ≤ f n := by
  apply D.ind (r:=fun i => i ≤ f i)
    ((Num.norm (V.root _)).le ((FnV.fixed h).call (Num.norm (V.root _)))) (zle _) _ n
  exact fun i hi => Sle.mpr (llt hi (g i))

theorem interval {f : Fn M} (h : Inside f) (g : ∀ n, f n < f (S n))
    {a t : N M} (e : f a ≤ t) :
    ∃ n, a ≤ n ∧ f n ≤ t ∧ t < f (S n) := by
  have d : D (base M) (fun x => a ≤ asN M x ∧ t < f (S (asN M x))) := by
    obtain ⟨_,rfl⟩ := h.repr
    jl
  obtain ⟨n,⟨l,v⟩,u⟩ := IU823FO.Machine.least
    (P:=fun n => a ≤ n ∧ t < f (S n)) d
    ⟨plus a t,leP _ _,tll (llt (leQ _ _) (next _)) (rising h g _)⟩
  refine ⟨n,l,?_,v⟩
  rcases l with rfl|l
  · exact e
  rcases casesN n with rfl|⟨j,rfl⟩
  · exact (lt0 _ l).elim
  exact (total _ _).resolve_right fun t => u j (next j) ⟨ltS.mp l,t⟩

variable {s : Fn M} {U : Real M}

theorem no_breaks (h : CatData I e a F s U) (p : Partition M Y) (f : Into M I Y F)
    (go : ∀ n w : N M, lo (lo w) = lo (hi w) → ∃ z, Breaks s U n w z) : False := by
  obtain ⟨c,hc,_,step⟩ := branch (P:=fun w : N M => lo (lo w) = lo (hi w))
    (fun t => t.lo.lo.eq t.hi.lo) (breaksD h.1 U) (b:=cp 0 0) (by simp)
    go (fun _ _ _ r => r.2.2.1)
  obtain ⟨v,rfl⟩ := hc.repr
  let C := val M v
  obtain ⟨x,hx⟩ := fusion (c:=fun i => lo (C i)) (graph_exists (by unfold C; jl))
    (fun i => (step i).1)
  obtain ⟨y,hy⟩ := fusion (c:=fun i => hi (C i)) (graph_exists (by unfold C; jl))
    (fun i => (step i).2.1)
  have r := fun i => (step i).2.2.2 x y (hx _) (hy _)
  have tail : RowTail x y := by
    let L (i) := lo (lo (C i))
    have d : Inside L := graph_exists (by unfold L C; jl)
    intro i
    refine ⟨L (S i),fun j u => ?_⟩
    obtain ⟨n,l,b,t⟩ := interval d (fun k => (step k).1.1) (ll u (cpR i j))
    exact (r n).2.2.2 _ b t (by rw [lo_cp]; exact Sle.mp l)
  obtain ⟨n,hn⟩ := (match_iff h p f (r:=x) (t:=y)
    (fun k => (r k).1) (fun k => (r k).2.1)).mpr (unchanged I e a F tail)
  exact (r n).2.2.1 hn

theorem category_local (ad : AD M) (p : Partition M Y) (f : Into M I Y F) (e a : M.obj) :
    ∃ (U : Real M) (n u v : N M), Dense U ∧ lo u = lo v ∧
      ∀ r t, AllOpen U r → AllOpen U t → InCyl r u → InCyl t v →
        Tied n (lo u) r t → cell I e a F r = cell I e a F t := by
  obtain ⟨s,U,h⟩ := regular_lists ad p f e a
  obtain ⟨n,g⟩ := not_forall.mp (no_breaks h p f)
  obtain ⟨w,z⟩ := not_forall.mp g
  have l : lo (lo w) = lo (hi w) := by
    apply Classical.byContradiction
    exact fun c => z fun t => (c t).elim
  refine ⟨U,n,lo w,hi w,h.2.1,l,fun r t u v hr ht tied => ?_⟩
  apply (match_iff h p f u v).mp
  apply Classical.byContradiction
  exact fun ne => z fun k => break_step h k u v hr ht tied (fun q => ne ⟨n,q⟩)

end IU221FO
