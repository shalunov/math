import IU13BLLiftRank

/-! Use the ground strength witness high enough to contain one transitive
set of names including the hierarchy graph for the requested extension
height. Its interpretation is a common domain for relativization. -/
namespace IU13B1.SmallNames
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection
open IU13B1.Large IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (A : Presentation P) {G : Set M.obj} (g : Generic P G)
  {δ θ V H κ l b f L R D N B j : M.obj}

open IU13B1.Large.Emb.Eval IU13B1.Large.Lift
variable {T U Y Z K : (extension A g).obj}
variable {Q : IU11121.Forcing.Order M.toSets} (C : Presentation Q)

theorem strength (h : Inaccessible M δ) (v : levels M δ V)
    (m : M.Map f A.carrier b) (inj : M.InjOn f A.carrier) (d : M.mem b δ)
    (tf : LabelFilter A g f T) (o : LabelOrder A b f C.carrier C.edges)
    (k : levels (extension A g) (check A g δ) K)
    (ik : Inaccessible M κ) (kd : M.mem κ δ) (bk : M.mem b κ)
    (s : Stable C (M.app V δ) B) (vy : Value (extension A g) T (check A g B) Y)
    (up : UpTo A g T U V δ C.carrier C.edges B κ)
    (u : ∀ x, M.mem x (M.app V δ) → ((extension A g).mem (check A g x) U ↔
      ∃ y, (extension A g).mem y Y ∧ Value (extension A g) T (check A g x) y))
    (sy : (extension A g).sub Y ((extension A g).app K (check A g δ))) :
    ∀ a, (extension A g).mem a (check A g δ) →
      Strength (extension A g) (check A g δ) Y (check A g κ) a := by
  let E := extension A g
  let i := base A g
  have wg := trace_generic A g C m inj o
  intro a ha ξ ox lt
  obtain ⟨R,w⟩ := levels.exists_of_ordinal ox
  obtain ⟨c,hc,q⟩ := bounded_names A g h v m inj d tf k a ha
  obtain ⟨z,hz,rfl⟩ := (old_members A g _ _).mp ha
  obtain ⟨p,hp,cp,zp⟩ := Dom.above_both h hc hz
  obtain ⟨l,ld,kl,pl⟩ := Dom.above_both h kd hp
  obtain ⟨_,L,labels,edge⟩ := labels_total M C.carrier κ
  obtain ⟨W,tw,top,_,ml,u₀,mu,vu⟩ := cover_parameters A g m inj tf (M.app V δ) B L (E.pair R ξ)
  obtain ⟨t,ot,_,r,lim,high⟩ := limit_height (next_ordinal h.1.1) (at_top _ _) W
  obtain ⟨H,N,j,fv,n,e,mk,fix,tj,incl,_,md,fd,mr,fr,mb,ev⟩ :=
    up _ kl ld t ot (r.first ot)
  have tx := fv.trans ot (at_top _ _)
  have mw := high _ fv
  have mt := tx _ mw _ top
  obtain ⟨X,Z,J,pair⟩ := pair_names A g tx n e.1 T
  obtain ⟨critical,below⟩ := critical_pairs A g o tf tx n e md fd labels (tx _ mw _ ml) edge fix pair
  have fixed (p) (hp : Q.valid p) : M.app j p = p :=
    fix p (ik.1.1.1 _ bk _ (o.2.1 _ ((C.valid _).mpr hp)))
  have em := paired_embedding A g C wg ot lim fv n e md mr fr fixed (traced A g tf) pair
  have om := tx _ mk _ ik.2.1
  have fo (i) (hi : M.mem i M.omega) := fix _ (ik.1.1.1 _ ik.2.1 _ hi)
  obtain ⟨D,D',j',a,a',b₁,b₂,alg,tie⟩ :=
    lift_world C wg A g ot lim fv n e md mr fr fixed om fo mw tw ⟨_,top⟩
      (traced A g tf) pair em
  have param := (a _).mpr ⟨_,(i.mem _ _).mpr mu,vu⟩
  obtain ⟨_,read⟩ := predicate_pair A g C wg ot lim fv n e md mr fr fixed
    (traced A g tf) pair mt mb (v.trans h.1.1 (at_top _ _)) s vy
  have sub := h.1.1.2.1 _ ld _ pl
  have move := (old_iff A g _ _).mpr (e.map_trans n mk ik.1.1.1 _ tj _ (sub _ zp))
  have cov := v.mono h.1.1 (below_top ld) (sub _ cp)
  have image := cover_image v ot r fv n e ld incl
  refine Exists.elim ( lift_rank (κ := check A g κ) b₁ b₂ alg ox w k param lt
    ((i.mem _ _).mpr kd) ha ?_ sy tie (fun _ hi => map_at em.1 (below _ hi)) ?_ ?_) ?_
  · intro y hy
    obtain ⟨x,hx,lx⟩ := q y hy
    have high' : M.sub (M.app V c) (M.app j W) :=
      fun x hx => e.map_trans n mw tw _ ((e.mem_iff mt mw).mpr top) _ (image x (cov _ hx))
    exact (a' _).mpr ⟨x,sub_image i high' x hx,lx⟩
  · rw [map_at em.1 critical]
    exact move
  · intro y hy
    obtain ⟨a,ma,va⟩ := q y hy
    obtain ⟨x,mx,rfl⟩ := (old_members A g _ _).mp ma
    have xl := cov _ mx
    have right := read x (image x xl) y va
    have p' := (u x (v.mono h.1.1 (at_top _ _) ld x xl)).symm.trans (ev x xl)
    apply Iff.trans _ (p'.trans right.symm)
    exact ⟨fun hy' => ⟨_,hy',va⟩,fun ⟨_,hy',va'⟩ => va'.unique va ▸ hy'⟩
  · rintro N' ⟨k',tr,el,props⟩
    exact ⟨R,N',k',w,tr,el,props⟩

end IU13B1.SmallNames
