import FirstJump.Scalar.Internal.Export
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Scalar.Internal
universe u
variable {M : Model.{u}}
open Classical RR.Internal.Rounding RR.Internal.Energy RR.Internal.Cubical
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
variable {Γ : Type u} {A : Ctx M Γ} {i j k l : Γ → N M}
variable {a b c d e f g h m n p q r s t x y z u₀ v₀ : N M}
variable {X Y Z R T W V U : Real M}

variable {B : Real M} {Q : Real M → Prop} {j₀ : N M}

def swap (Q : Real M → Prop) (r : Real M) := Q (join (oddTape r) (evenTape r))

theorem swap_pair (Q : Real M → Prop) (X Y : Real M) : swap Q (join X Y) ↔ Q (join Y X) := by
  rw [swap,(unpair _ _).1,(unpair _ _).2]

theorem swapR (u : Region M Q) : Region M (swap Q) := fun v => u ((oddD v).join (evenD v))

theorem swap_size (u : Region M Q) (n : N M) : size (swap Q) (ev n) = size Q (ev n) := by
  refine (pairRanks_card (swapR u) n).eq ?_
  let v := Num.norm (V.root M)
  apply (pairRanks_card u n).map (f:=fun z => cp (hi z) (lo z)) (graph_exists (v.hi.cp v.lo))
  · rintro _ _ ⟨X,Y,rfl,_⟩ ⟨W,Z,rfl,_⟩ e
    simp only [lo_cp,hi_cp] at e
    obtain ⟨a,b⟩ := cp_inj e
    rw [a,b]
  intro i
  constructor
  · rintro ⟨X,Y,rfl,h⟩
    exact ⟨_,⟨Y,X,rfl,(swap_pair _ _ _).mp h⟩,by simp only [lo_cp,hi_cp]⟩
  rintro ⟨_,⟨X,Y,rfl,h⟩,rfl⟩
  exact ⟨Y,X,by simp only [lo_cp,hi_cp],(swap_pair _ _ _).mpr h⟩

theorem swap_force (X Z : Real M) (Q : Real M → Prop) (n : N M) :
    ForceTwo X Z Q n = ForceTwo Z X (swap Q) n := by
  funext r
  exact propext ⟨fun a Y W p q => (swap_pair _ _ _).mpr (a W Y q p),
    fun a Y W p q => (swap_pair _ _ _).mp (a W Y q p)⟩

theorem TwoLaw.charge_reverse (v : TwoLaw X Z U B) (l : rank Z n ≤ rank X n) (j : N M) :
    det (pow n) (rank Z n) (rank X n) ⊠ charge B j (ev n) ≤
    scale (pow n) ⊠ scale (pow n) ⊠ charge U j (ev n) := by
  change det _ _ _ ⊠ size (stage B j (ev n)) (ev n) ≤ _
  rw [show stage B j (ev n) = ForceTwo X Z (stage U j (ev n)) n from funext fun R => propext (v j n R),swap_force]
  have a := joint_count (swapR (stageR U j (ev n))) l
  rw [swap_size (stageR _ _ _)] at a
  exact a

theorem TwoLaw.density_reverse (v : TwoLaw X Z U B) (w : BoundBy U j₀ p q)
    (l : rank Z n < rank X n) :
    BoundBy B j₀ (scale (pow n) ⊠ scale (pow n) ⊠ p)
      (innerDet (pow n) (rank Z n) (rank X n) ⊠ q) := by
  intro m
  let k := ev (n ⊞ m)
  have z := cross_charge B j₀ (m:=m) (n:=k) (ll (leQ _ _) (leP _ _))
  have t := det_ratio l m (v.charge_reverse (.inr (rank_persists l (leP n m))) j₀)
  have a := times_mono z (innerDet (pow n) (rank Z n) (rank X n) ⊠ q)
  have b := times_mono t (q ⊠ pow m)
  have c := times_mono (w k) (scale (pow n) ⊠ scale (pow n) ⊠ pow m)
  apply strip_mul (pow_pos k)
  exact ll (.inl (by ac_rfl)) (ll a (ll (.inl (by ac_rfl))
    (ll b (ll (.inl (by ac_rfl)) (ll c (.inl (by ac_rfl)))))))

def absDet (X Z : Real M) (n : N M) :=
  if rank X n < rank Z n then innerDet (pow n) (rank X n) (rank Z n)
    else innerDet (pow n) (rank Z n) (rank X n)

theorem positive_depth (x : Interior X) (z : Interior Z) (h : Separated X Z ∨ Separated Z X) :
    ∃ n, 0 < absDet X Z n := by
  rcases h with h|h
  · obtain ⟨n,a,v⟩ := separating_depth x z h
    exact ⟨n,by rw [absDet,ite_eq_left a];exact v⟩
  obtain ⟨n,a,v⟩ := separating_depth z x h
  exact ⟨n,by rw [absDet,ite_eq_right (nlt (.inr a))];exact v⟩

theorem TwoLaw.abs_density (v : TwoLaw X Z U B) (w : BoundBy U j₀ p q) (h : 0 < absDet X Z n) :
    BoundBy B j₀ (scale (pow n) ⊠ scale (pow n) ⊠ p) (absDet X Z n ⊠ q) := by
  unfold absDet at *
  split at h
  · rename_i a
    rw [ite_eq_left a]
    exact v.density w a
  rename_i a
  rw [ite_eq_right a]
  rcases (total _ _).resolve_right a with e|e
  · rw [e,innerDet,(cut_le _ _).mpr (.inr (next _)),times_zero,zeroL,zeroL] at h
    exact (ir _ h).elim
  exact v.density_reverse w e

theorem strip_interior {ℓ : N M} (h : Strip ℓ X) : Interior X := by
  obtain ⟨a,b⟩ := h ℓ
  refine ⟨ℓ,(split_lt _ _).resolve_right ?_,(split_lt _ _).resolve_right ?_⟩
  · intro u
    rw [anti u (zle _),show S (0:N M) = 1 from rfl,unit_times] at a
    exact nlt a (depth_large _)
  intro u
  have e := anti u (Sle.mpr (rank_bound X ℓ))
  rw [e,plus_one,Exit.cut_plus,unit_times,← plus_one,← e] at b
  exact nlt b (depth_large _)

end FirstJump.Scalar.Internal
