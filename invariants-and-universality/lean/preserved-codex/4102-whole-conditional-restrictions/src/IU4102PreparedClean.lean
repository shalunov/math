import IU4102MatchOriginal

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU311Internal IU4101RawPayload
open IU4101BottomBoard IU4101ZeroPrefix Classical
noncomputable section
namespace IU4102.Native
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] instRosterMem
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {X Y B T x y f g p q z₀ d v j k i a w I z o e N₀ h c₀ c₁ p₀ p₁ e₀ e₁ q₀ q₁ V₀ V₁ : M.obj}

open IU4101Fusion IU4101Chart IU4101CanonicalRawPoint IU4102PreparedSplit
open IU4101CanonicalBottomBank IU4101CanonicalBottomMatches IU4101BottomExtension
open IU4101LookupPoolAlignment IU4101Lock
variable (s : Setting M) (b : Batch M) {D₀ U U' : M.obj}

theorem preparedPayload (act : Actual s b D₀) (x : M.obj) (n : N M) :
    (IU4101ProductRows.zeroEncode (read M (read M (prepared (bookOf s b) x) s.z) n.v)).v =
      valueAt (IU4101LookupPoolAlignment.Aligned b.p) s.z x n := by
  let P := IU4101LookupPoolAlignment.Aligned b.p
  let G := canonicalBoard P s.z x
  obtain ⟨ar,readG⟩ := canonical_board_exact (D:=x) (z:=s.z) act.raw
  have e : read M (prepared (bookOf s b) x) s.z = bottomRoster G :=
    actual_bottom_field (P:=s.P) (T:=s.T) (B:=s.B) (C:=s.C) (E:=s.E) (D:=x)
      act.raw b.table s.trees s.zero s.allocation s.za
  obtain ⟨roster,rd⟩ := bottom_roster_actual G
  rw [e,read_old roster (rd n),bottomDatum,encode_bottom_datum]
  let r : Real M := ⟨read M G (S n).v,(M.power_spec _ _).mp (ar.2 _ (S n).ok)⟩
  exact (congrArg Real.v (view_eq r)).trans (readG n)

theorem preparedClean (act : Actual s b D₀) (x : M.obj) :
    BottomClean s.z (IU4101LookupPoolAlignment.Aligned b.p) (prepared (bookOf s b) x) := by
  obtain ⟨inj,all⟩ := exact_values (z:=s.z) (D:=x) act.raw
  constructor
  · intro m n mw nw eq
    have same := preparedPayload s b act x ⟨m,mw⟩
    change (IU4101ProductRows.zeroEncode (read M (read M (prepared (bookOf s b) x) s.z) m)).v = _ at same
    rw [eq] at same
    exact congrArg N.v (inj _ _ (same.symm.trans (preparedPayload s b act x ⟨n,nw⟩)))
  intro n nw
  exact printed_pool ((all _).mp ⟨⟨n,nw⟩,(preparedPayload s b act x _).symm⟩)

theorem alignedClean (act : Actual s b D₀) (al : AlignedSplit s b x y k U U' X Y c₀ c₁) :
    CleanPair s.z k c₀ c₁ (IU4101LookupPoolAlignment.Aligned b.p) X Y := by
  have left := (preparedClean s b act x).transport s.zero s.za al.left
  have right := (preparedClean s b act y).transport s.zero s.za al.right
  refine ⟨left,right,?_⟩
  intro m n mw nw eq
  by_cases zk : IU4102.void k
  · left
    refine ⟨zk, (al.raw_iff s b act m n).mpr ?_⟩
    have e := IU4103.emptyEq s.P.H zk s.zero
    subst k
    have xr := legal_read_old al.left.target.family s.za
    have yr := legal_read_old al.right.target.family s.za
    exact ⟨zero_siblings s m n,_,⟨_,xr,legal_read_old (al.left.target.roster xr) mw⟩,
      ⟨_,yr,eq.symm ▸ legal_read_old (al.right.target.roster yr) nw⟩⟩
  right
  have low : M.mem s.z k := by
    rcases IU4103.comparable s.P.H s.trees.height s.za al.prior.here with (h|rfl)|h
    · exact h
    · exact (zk s.zero).elim
    exact (s.zero _ h).elim
  have both := (al.below _ low _).mp (legal_read_old al.left.target.family s.za)
  rw [read_old al.right.target.family both] at eq
  exact ⟨zk,left.1 _ _ mw nw eq⟩

#print axioms preparedPayload
#print axioms preparedClean
#print axioms alignedClean
end IU4102.Native
