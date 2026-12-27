import DouchaReservePrefix16410

/-! Construct the actual internally finite, strictly increasing
rational budget ladder with a verified spare slot at the end.
The zero stage keeps the literal original radius code. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 106000000
set_option maxRecDepth 24500

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

def RawReserveEntry (M : ZFCModel.{0}) (w z one P E D i code : M.obj) : Prop :=
  ∃ S a, ReservePrefixAt M z one P E i S ∧ M.mem a w ∧
    M.Equinum S a ∧ a ≠ z ∧ code = M.ordered a D

theorem dRawReserveEntry (M : ZFCModel.{0}) (w z one P E den i code : Nat) :
    M.D (fun e => RawReserveEntry M (e w) (e z) (e one) (e P) (e E) (e den) (e i) (e code)) := by
  unfold RawReserveEntry
  exact D.some (D.some ((dReservePrefixAt M (z+2) (one+2) (P+2) (E+2) (i+2) 1).both
    ((D.atom M 0 (w+2)).both ((D.equi M 1 0).both ((D.equal M 0 (z+2)).neg.both
    (D.orderedEq M (code+2) 0 (den+2)))))))

def ReserveEntry (M : ZFCModel.{0}) (w z one P E D initial i code : M.obj) : Prop :=
  (i = z ∧ code = initial) ∨ (i ≠ z ∧ RawReserveEntry M w z one P E D i code)

theorem dReserveEntry (M : ZFCModel.{0}) (w z one P E den initial i code : Nat) :
    M.D (fun e => ReserveEntry M (e w) (e z) (e one) (e P) (e E) (e den) (e initial) (e i) (e code)) := by
  unfold ReserveEntry
  exact ((D.equal M i z).both (D.equal M code initial)).either
    ((D.equal M i z).neg.both (dRawReserveEntry M w z one P E den i code))

theorem finite_ordinal_representative_unique {a b : M.obj}
    (aw : M.mem a M.omega) (bw : M.mem b M.omega) (e : M.Equinum a b) : a = b := by
  rcases M.omega_ord.2.2 _ _ aw bw with eq|lt|gt
  · exact eq
  · exact (smaller (M.finite_card bw) lt (sym_bound e)).elim
  · exact (smaller (M.finite_card aw) gt (small_of_equinum e)).elim

theorem reserve_entry_unique {P E D initial i v v' : M.obj}
    (h : ReserveEntry M M.omega M.empty M.one P E D initial i v)
    (h' : ReserveEntry M M.omega M.empty M.one P E D initial i v') : v = v' := by
  rcases h with ⟨eq,h⟩|⟨ne,S,a,pre,aw,card,ap,eq⟩ <;>
  rcases h' with ⟨eq',h'⟩|⟨ne',S',a',pre',aw',card',ap',eq'⟩
  · exact h.trans h'.symm
  · exact (ne' eq).elim
  · exact (ne eq').elim
  · have same := reserve_prefix_unique pre pre'
    have nSame := finite_ordinal_representative_unique aw aw'
      (equinum_transitive (token_equinum_symm card) (same.symm ▸ card'))
    rw [nSame] at eq
    exact eq.trans eq'.symm

structure ProgressiveReserve (M : ZFCModel.{0}) (Q N caps : M.obj) (old bound : Radius M) : Prop where
  map : M.Map caps (M.succ N) Q
  zero : M.app caps M.empty = M.ordered old.num old.den
  last : ∃ r : Radius M, M.app caps N = M.ordered r.num r.den ∧ r.le bound ∧ ¬bound.le r
  step : ∀ i, M.mem i N → ∃ r s : Radius M, M.app caps i = M.ordered r.num r.den ∧
    M.app caps (M.succ i) = M.ordered s.num s.den ∧ r.le s ∧ ¬s.le r
  allocation : ∃ (eps total share : Radius M) (D P E V T : M.obj), old.sum eps total ∧ total.le bound ∧
    ReserveTokens M old eps total share (M.succ N) D P E V T ∧
    ∀ i, M.mem i (M.succ N) → ∃ (S : M.obj) (r : Radius M),
      ReservePrefix M P E i S ∧ M.sub S T ∧ M.app caps i = M.ordered r.num r.den ∧
      TokenMass M S D r.num r.den

theorem progressive_reserve_exists {Q N : M.obj} {old bound : Radius M}
    (Qprod : M.Product M.omega M.omega Q) (Nw : M.mem N M.omega)
    (oldLe : old.le bound) (strict : ¬bound.le old) :
    ∃ caps, ProgressiveReserve M Q N caps old bound := by
  obtain ⟨eps,total,sum,totalLe⟩ := radius_positive_slack bound old oldLe strict
  have mW := M.laws.infinity.1.2 _ Nw
  have m0 := M.succ_ne N
  obtain ⟨share,D,P,E,V,T,B⟩ := reserve_tokens_exists mW m0 sum
  let zcode := M.ordered old.num old.den
  let env := push M.omega (push M.empty (push M.one (push P (push E (push D (M.env zcode))))))
  obtain ⟨F,Frel⟩ := M.relate (M.succ N) Q env
    (fun e => ReserveEntry M (e 2) (e 3) (e 4) (e 5) (e 6) (e 7) (e 8) (e 0) (e 1))
    (dReserveEntry M 5 6 7 8 9 10 11 0 1)
  change M.Rel (M.succ N) Q F (ReserveEntry M M.omega M.empty M.one P E D zcode) at Frel
  have into (i : M.obj) (it : M.mem i (M.succ N)) : M.sub i (M.succ N) :=
    M.omega_ord.2.1 _ mW _ it
  obtain ⟨Fmap,Fread⟩ := Frel.map (fun i it => by
    classical
    by_cases iz : i = M.empty
    · refine ⟨zcode,(Qprod _).mpr ⟨_,_,old.numNat,old.denNat,rfl⟩,.inl ⟨iz,rfl⟩,?_⟩
      exact fun q _ hr => reserve_entry_unique hr (.inl ⟨iz,rfl⟩)
    · obtain ⟨S,Spre,sub⟩ := reserve_prefix_exists (into i it) B.product B.tags
      obtain ⟨a,aw,card⟩ := finite_sub sub B.finite
      have nz : a ≠ M.empty := by
        obtain ⟨x,xs⟩ := token_emem (reserve_prefix_nonempty B.oldPositive Spre)
        obtain ⟨f,mf,_,_⟩ := card
        exact nonempty_set (mf.2 _ xs).1
      have row : ReserveEntry M M.omega M.empty M.one P E D zcode i (M.ordered a D) :=
        .inr ⟨iz,S,a,Spre,aw,card,nz,rfl⟩
      exact ⟨_,(Qprod _).mpr ⟨_,_,aw,B.denominator,rfl⟩,row,fun _ _ h => reserve_entry_unique h row⟩)
  have zero := (Fread _ (collapse_zero_bound Nw)).elim And.right (fun e => (e.1 rfl).elim)
  have witness (i : M.obj) (it : M.mem i (M.succ N)) :
      ∃ (S : M.obj) (r : Radius M), ReservePrefix M P E i S ∧ M.sub S T ∧
        M.app F i = M.ordered r.num r.den ∧ TokenMass M S D r.num r.den := by
    rcases Fread i it with ⟨iz,eq⟩|⟨_,S,a,Spre,aw,card,nz,eq⟩
    · subst i
      obtain ⟨S,pre,sub⟩ := reserve_prefix_exists (into _ it) B.product B.tags
      exact ⟨S,old,pre,sub,eq,token_mass_rebase B.oldMass (token_equinum_symm (reserve_prefix_zero pre))
        (token_equinum_refl _)⟩
    · let r : Radius M := ⟨a,D,aw,B.denominator,nz,B.denominatorPositive⟩
      have sub := reserve_prefix_sub (into _ it) Spre (reserve_prefix_full B.product B.tags)
      exact ⟨S,r,Spre,sub,eq,token_mass_exact_denom (token_equinum_symm card)⟩
  have terminal : ∃ r : Radius M, M.app F N = M.ordered r.num r.den ∧ r.le bound ∧ ¬bound.le r := by
    obtain ⟨S,r,h,sub,eq,mass⟩ := witness N ((M.mem_succ _ _).mpr (.inr rfl))
    have spare : StrictCard M S T := reserve_prefix_spare_strict mW ((M.mem_succ _ _).mpr (.inr rfl))
      B.extraPositive B.finite h (reserve_prefix_full B.product B.tags)
    have low := token_mass_monotone B.denominator B.denominatorPositive mass B.totalMass spare.1
    refine ⟨r,eq,exact_radius_compare_trans low totalLe,?_⟩
    intro back
    exact spare.2 (token_mass_reflect_order B.finite (finite_sub sub B.finite) B.totalMass mass
      (exact_radius_compare_trans totalLe back))
  have step (i : M.obj) (inN : M.mem i N) : ∃ r s : Radius M, M.app F i = M.ordered r.num r.den ∧
      M.app F (M.succ i) = M.ordered s.num s.den ∧ r.le s ∧ ¬s.le r := by
    have iw := M.omega_ord.1 _ Nw _ inN
    obtain ⟨S,r,pre,sub,eq,rm⟩ := witness _ ((M.mem_succ _ _).mpr (.inl inN))
    obtain ⟨S',s,pre',sub',eq',sm⟩ := witness _ (budget_succ_in_prefix Nw inN)
    have fr := finite_sub sub B.finite
    have fs := finite_sub sub' B.finite
    have incr := reserve_prefix_spare_strict (M.laws.infinity.1.2 _ iw) ((M.mem_succ _ _).mpr (.inr rfl))
      B.extraPositive fs pre pre'
    exact ⟨r,s,eq,eq',token_mass_monotone B.denominator B.denominatorPositive rm sm incr.1,
      fun h => incr.2 (token_mass_reflect_order fs fr sm rm h)⟩
  exact ⟨F,Fmap,zero,terminal,step,⟨eps,total,share,D,P,E,V,T,sum,totalLe,B,witness⟩⟩

end IU16410.DouchaMixed
