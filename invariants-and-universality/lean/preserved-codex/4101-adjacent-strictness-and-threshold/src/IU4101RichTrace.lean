import IU4101RichRules
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101Rich
open IU823FO IU4101ChartLift IU4101Chart IU4101LimitLocation
open IU4101InternalCollapse IU4102.Native IU4103
attribute [local instance] IU4101Fusion.instMem
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4000000
variable {A : WiringData M} {a W I F U D F' U' D' i j R : M.obj}

open IU4101ActualRankQueries IU4101Sync

theorem samples_iff_covers (lay : IU4101Rich.Layout A a W)
    (X : Realized A a W I F U D) (Y : Realized A a W I F' U' D')
    (ii : i ∈ I) :
    SameSamples F F' i ↔ Covers U U' i ∧ Covers U' U i := by
  have one {G T Z f x : M.obj} (r : Realized A a W I G T Z)
      (fi : IU4102.val G i f) :
      (∃ k, IU4102.val f k x) ↔ ∃ k : N M, rawPath i T k = x := by
    rw [r.logical lay ii]
    obtain ⟨_,fm⟩ := r.streams i f fi
    constructor
    · rintro ⟨d,dx⟩
      exact ⟨⟨d,(typed fm dx).1⟩,by unfold rawPath; rw [read_old r.fg fi,read_old fm dx]⟩
    · rintro ⟨d,rfl⟩
      unfold rawPath
      rw [read_old r.fg fi]
      exact ⟨d.v,legal_read_old fm d.ok⟩
  constructor
  · intro samples
    obtain ⟨f,fi⟩ := total X.fg ii
    obtain ⟨h,hi'⟩ := total Y.fg ii
    have e (x : M.obj) := (one (x := x) X fi).symm.trans
      ((samples f h fi hi' x).trans (one Y hi'))
    exact ⟨fun k => by
      obtain ⟨l,eq⟩ := (e _).mp ⟨k,rfl⟩
      exact ⟨l,eq.symm⟩,fun l => by
      obtain ⟨k,eq⟩ := (e _).mpr ⟨l,rfl⟩
      exact ⟨k,eq.symm⟩⟩
  · rintro ⟨fwd,back⟩ f h fi hi' x
    rw [one X fi,one Y hi']
    constructor
    · rintro ⟨k,rfl⟩
      obtain ⟨l,e⟩ := fwd k
      exact ⟨l,e.symm⟩
    · rintro ⟨l,rfl⟩
      obtain ⟨k,e⟩ := back l
      exact ⟨k,e.symm⟩

theorem twin_congr {R S : N M → N M → Prop} {u v : N M → Prop}
    (eq : ∀ k l, R k l ↔ S k l) : Twin u v R ↔ Twin u v S := by
  unfold Twin
  simp only [eq]

theorem tag_past {T b : M.obj} (oi : IU4102.ord i) (pr : past T i R)
    (bi : b ∈ i) : TagMatch A R U U' b ↔ TagMatch A T U U' b := by
  have pp (k l : N M) : Parents A R b k l ↔ Parents A T b k l := by
    apply forall_congr'
    intro r
    exact forall_congr' (fun rb => twin_congr (link_past pr (oi.1 b bi r rb)))
  unfold TagMatch
  simp only [link_past pr bi,pp]

theorem twin_past {T b : M.obj} (pr : past T i R)
    (bi : b ∈ i) : TwinAll R b ↔ TwinAll T b :=
  twin_congr (link_past pr bi)

theorem tag_d (A : WiringData M) (R U U' : M.obj) :
    IU823FO.D (base M) (TagMatch A R U U') := by
  apply IU823FO.D.allN
  apply IU823FO.D.allN
  let i := (V.root M).up.up
  let k := Num.norm (V.last (base M)).up
  let l := Num.norm (V.last (base M).up)
  let B := (base M).up.up
  refine ((k.cp l).v.mem ((V.const R).rd i)).iff
    (((path_d i (V.const U) k).eq (path_d i (V.const U') l)).and ?_)
  apply IU823FO.D.all
  apply (succ_code (V.last B) i.up).imp
  apply IU823FO.D.all
  apply ((V.last B.up).mem i.up.up).imp
  apply twin_d _ _ (V.const R) (V.last B.up)
  · exact ancestry_d A i.up.up.up k.up.up.up (V.last B.up).up (Num.norm (V.last B.up.up))
  · exact ancestry_d A i.up.up.up l.up.up.up (V.last B.up).up (Num.norm (V.last B.up.up))

theorem twin_d_all (R : M.obj) : IU823FO.D (base M) (TwinAll R) := by
  have yes : IU823FO.D (base M).up (fun _ => True) :=
    (IU823FO.D.no _).neg.congr (fun _ => iff_true_intro id)
  exact twin_d (U := fun _ _ => True) (W := fun _ _ => True) yes yes (V.const R) (V.root M)

end IU4101Rich
