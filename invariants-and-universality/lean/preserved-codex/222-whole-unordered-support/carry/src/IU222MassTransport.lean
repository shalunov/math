import IU222UnitAdd
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P Q : Real M → Prop} {Y : Real M → Real M} {k m : N M}

theorem units_from_size (p : Region M P)
    (m k : N M) : stretch (units P k) m ≤ stretch (size P m) k := by
  obtain ⟨t,l⟩ := exact_mask p m
  have a : Envelop P (finiteOpen t) :=
    fun r h => (finiteOpen_eq _ _ _).mpr ⟨_,(l _).mpr ⟨r,rfl,h⟩,own _ _⟩
  obtain ⟨j,c⟩ := (unit_spec p k).1 _ a
  have d := reaches_later c (leQ m j)
  let T := fun r => slice P m (Cyl r m)
  have q : Region M T := fun r => sliceD p (Num.const _) (cylD r (Num.const _))
  have b : Local m T := by
    intro r s h
    unfold T; rw [cyl_eq h]; exact id
  have e : size T m = size P m := by
    have t : slice T m = slice P m := by
      funext w; apply propext
      exact ⟨fun ⟨r,u,z⟩ => u.symm ▸ z,fun ⟨r,u,z⟩ => ⟨r,u,r,rfl,z⟩⟩
    rw [size,t]; rfl
  have z : charge (finiteOpen t) 0 (plus m j) ≤ size T (plus m j) := by
    apply size_mono (stageR _ _ _) q
    intro x y
    obtain ⟨w,h,g⟩ := (finiteOpen_eq _ _ _).mp (stage_open _ y)
    obtain ⟨r,rfl,o⟩ := (l _).mp h
    exact ⟨r,cyl_eq (rev (agreeCyl g)),o⟩
  rw [size_scale q b,e] at z
  have r := ll d (stretch_mono k z)
  rw [stretch_assoc,stretch_swap (size P m)] at r
  exact cancel_stretch r

/-- Compare projections of arbitrary internal events. Choose the least
realized output word above each source word. Different inputs to this
finite injection require no uniform choice of real representatives. -/
theorem projected_le (p : Region M P) (q : Region M Q) (y : SignalD M Y)
    (maps : ∀ r, P r → Q (Y r))
    (inj : ∀ r s, P r → P s → Agree (Y r) (Y s) m → Agree r s m) :
    size P m ≤ size Q m := by
  let L := fun u v => ∃ r, P r ∧ u = Cyl r m ∧ v = Cyl (Y r) m
  have t : SeqDef M L := by
    intro Γ A i j a b
    apply D.exR
    let r := RV.view (V.last A)
    exact (p r).and ((a.up.eq (cylD r (Num.const _))).and
      (b.up.eq (cylD (y r) (Num.const _))))
  let f := fun i => minim (L i)
  have a : Inside f := graph_exists (minD (P:=fun z => L (asN M z))
    (t (Num.norm (V.root M)).up (Num.norm (V.last _))))
  have c (u) (h : slice P m u) : L u (f u) := by
    obtain ⟨r,e,v⟩ := h
    exact (min_spec (t.row _) ⟨_,r,v,e,rfl⟩).1
  apply (size_card p m).le (size_card q m) a
  · intro u v
    obtain ⟨r,w,_,b⟩ := c _ v
    exact ⟨_,b,maps _ w⟩
  intro u v hu hv e
  obtain ⟨r,w,b,z⟩ := c _ hu
  obtain ⟨s,t,d,g⟩ := c _ hv
  exact b.trans ((cyl_eq (inj _ _ w t (cyl_agree (z.symm.trans (e.trans g))))).trans d.symm)

def ReflectsAt (P : Real M → Prop) (Y : Real M → Real M) (m : N M) :=
  ∀ r s, P r → P s → Agree (Y r) (Y s) m → Agree r s m

theorem mass_bound (ad : AD M) (p : Region M P) (q : Region M Q) (y : SignalD M Y)
    (maps : ∀ r, P r → Q (Y r))
    (refine_at : ∀ k, ∃ m, k ≤ m ∧ ReflectsAt P Y m) (k : N M) :
    units P k ≤ S (S (units Q k)) := by
  obtain ⟨_,U,u,z⟩ := unit_spec q k
  let A := fun j r => P r ∧ ¬ stage U 0 j (Y r)
  have d : ChoiceDef M A := fun j r => (p r).and
    (stageD (RV.const _) (Num.const _) j (y r)).neg
  have down : AntitoneR A := fun _ _ e _ h => ⟨h.1,fun t => h.2 (stage_mono e _ t)⟩
  obtain ⟨j,v⟩ := shrink_to_empty ad d down (fun r h =>
    ((covered _ _ _).mp (u _ (maps _ (h 0).1))).elim (fun m t => (h m).2 t)) k
  obtain ⟨m,l,t⟩ := refine_at j
  let R := fun r => P r ∧ stage U 0 m (Y r)
  have e : Region M R := fun r => (p r).and (stageR _ _ _ (y r))
  have b := projected_le (m:=m) e (stageR U 0 m) y (fun _ => And.right)
    (fun _ _ a c => t _ _ a.1 c.1)
  have w : units R k ≤ units Q k := by
    apply (total _ _).resolve_right
    intro bad
    exact z ⟨m,ll (stretch_mono _ (Sle.mpr bad))
      (ll (units_from_size e m k) (stretch_mono _ b))⟩
  apply ll _ (monoS (monoS w))
  apply units_loss p e (fun r => d (Num.const j) r) _ v
  intro r h
  by_cases a : stage U 0 j (Y r)
  · exact .inl ⟨h,stage_mono l _ a⟩
  exact .inr ⟨h,a⟩

end IU222FO.Decode
