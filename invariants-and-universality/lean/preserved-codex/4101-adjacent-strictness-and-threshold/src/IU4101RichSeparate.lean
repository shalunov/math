import IU4101RichCompare
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101Rich
open IU16410 IU823FO IU4101ChartLift IU4101Chart IU4101LimitLocation
open IU4101InternalCollapse IU4102.Native IU4103 IU4101Sync IU4101ADRecoding IU4101CodedForce
attribute [local instance] IU4101Fusion.instMem
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4000000
variable {I a W L B S C d T P G X g F U D B' S' C' d' T' Q J Y g' F' U' D' e : M.obj}


def SeekDiff (I B S j x y p : M.obj) :=
  (∃ z, z ∈ x ∧ z ∉ y) → ∃ z, z ∈ x ∧ z ∉ y ∧ Seek I B S j z p

def SplitAt (I B S e : M.obj) : BiTest M := fun t p q =>
  ∃ x y, IU4102.val p (lo t).v x ∧ IU4102.val q (lo (hi t)).v y ∧
    SeekDiff I B S (IU4101RawPayload.rank e (hi (hi t))) x y p

theorem seek_diff_d (I B S : M.obj) {Γ : Type u} {A : Ctx M Γ} {j x y p : Γ → M.obj}
    (dj : V A j) (dx : V A x) (dy : V A y) (dp : V A p) :
    IU823FO.D A (fun t => SeekDiff I B S (j t) (x t) (y t) (p t)) := by
  let z := V.last A
  apply IU823FO.D.imp
  · apply IU823FO.D.ex
    exact (z.mem dx.up).and (z.mem dy.up).neg
  · apply IU823FO.D.ex
    exact (z.mem dx.up).and ((z.mem dy.up).neg.and (seek_d I B S dj.up z dp.up))

theorem split_at (l : CanFill P G I B S) (r : CanFill Q J I B' S')
    (fr : Frame P G) (e : M.obj) : Paired P Q (SplitAt I B S e) := by
  classical
  constructor
  · intro Γ A t p q n u v
    apply IU823FO.D.ex
    apply IU823FO.D.ex
    let x := (V.last A).up
    let y := V.last A.up
    exact (code_val u.up.up n.lo.v.up.up x).and
      ((code_val v.up.up n.hi.lo.v.up.up y).and
        (seek_diff_d I B S (IU4101RawPayload.rank_code (V.const e) n.hi.hi.up.up) x y u.up.up))
  · intro t p q pp qq
    obtain ⟨p',pP,pr,x,px⟩ := l.domain _ p (lo t).ok pp
    obtain ⟨q',qQ,qs,y,qy⟩ := r.domain _ q (lo (hi t)).ok qq
    by_cases h : ∃ z, z ∈ x ∧ z ∉ y
    · obtain ⟨z,zx,zy⟩ := h
      obtain ⟨p'',pP',pr',hit⟩ := l.seek fr (IU4101RawPayload.rank e (hi (hi t))) z p' pP
      have ext := l.ext _ _ pr'
      exact ⟨p'',q',pP',qQ,fun v vp => ext v (l.ext _ _ pr v vp),r.ext _ _ qs,
        x,y,valSub ext px,qy,fun _ => ⟨z,zx,zy,hit⟩⟩
    · exact ⟨p',q',pP,qQ,l.ext _ _ pr,r.ext _ _ qs,x,y,px,qy,fun e => (h e).elim⟩

theorem stream_slot (r : Run M.omega a I L W B S C T X g F U D)
    {i : M.obj} (ii : i ∈ I) (k : N M) :
    ∃ n, n ∈ M.omega ∧ IU4102.val g n (rawPath i F k) := by
  obtain ⟨_,_,_,_,_,fm,read⟩ := (r.bank.2 i _).mp (legal_read_old r.bank.1 ii)
  obtain ⟨n,_,nx⟩ := (read k.v _).mp (legal_read_old fm k.ok)
  exact ⟨n,(typed r.map nx).1,nx⟩

theorem sampled_sub (s : System M.omega I L B S C d T P G)
    (r : Run M.omega a I L W B S C T X g F U D)
    {i j : M.obj} (ii : i ∈ I) (ji : j ∈ I)
    (sj : IU4102.succ j i) (k : N M) :
    IU4102.sub (rawPath i F k) (read M B j) := by
  obtain ⟨K,ik,fm⟩ := r.bank.maps_row (legal_read_old r.bank.1 ii)
  exact s.rich.successor i j K _ ik sj (legal_read_old s.rich.table ji) _
    (typed fm (legal_read_old fm k.ok)).2

theorem split_sample (s : System M.omega I L B S C d T P G)
    (r : Run M.omega a I L W B S C T X g F U D)
    {j p z : M.obj} (ji : j ∈ I) (px : p ∈ X)
    (zb : z ∈ read M B j) (seek : Seek I B S j z p) :
    ∃ n : N M, rawPath j F n = z := by
  obtain ⟨t,k,tk,kz⟩ := seek ji zb
  obtain ⟨_,_,b,_,jb,fm,read⟩ := (r.bank.2 j _).mp (legal_read_old r.bank.1 ji)
  have tz := (read t z).mpr ⟨k,read_old s.slots.slots jb ▸ tk,(r.take k z).mpr ⟨p,px,kz⟩⟩
  exact ⟨⟨t,(typed fm tz).1⟩,read_old fm tz⟩

theorem split_separates (ordI : IU4102.ord I) (idx : Index I e)
    (s : System M.omega I L B S C d T P G)
    (r : Run M.omega a I L W B S C T X g F U D)
    (r' : Run M.omega a I L W B' S' C' T' Y g' F' U' D')
    (hit : BothHit X Y (SplitAt I B S e)) : Separates I F F' := by
  intro i j ii sj k l diff
  have ji := ordI.1 i ii j (succMem sj)
  obtain ⟨m,em⟩ := idx.all j ji
  obtain ⟨u,uw,ux⟩ := stream_slot r ii k
  obtain ⟨v,vw,vy⟩ := stream_slot r' ii l
  obtain ⟨p,q,px,qy,x,y,up,vq,t⟩ := hit (cp ⟨u,uw⟩ (cp ⟨v,vw⟩ m))
  rw [lo_cp] at up
  rw [hi_cp,lo_cp] at vq
  rw [hi_cp,hi_cp,em] at t
  have xe := unique r.map ((r.take u x).mpr ⟨p,px,up⟩) ux
  have ye := unique r'.map ((r'.take v y).mpr ⟨q,qy,vq⟩) vy
  subst x
  subst y
  obtain ⟨z,zx,zy,seek⟩ := t diff
  obtain ⟨n,nz⟩ := split_sample s r ji px (sampled_sub s r ii ji sj k z zx) seek
  exact ⟨n,nz.symm ▸ zx,nz.symm ▸ zy⟩

end IU4101Rich
