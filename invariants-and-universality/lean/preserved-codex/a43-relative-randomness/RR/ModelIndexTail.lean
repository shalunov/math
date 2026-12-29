import RR.ModelMixedSign
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Rounding
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Joint Radius
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {x : Γ → Real M}
variable {R T E : Real M} {p : Op M} {k n d h : N M}

/-- For each finite output horizon, a single bound on the selected
index works outside a single finite stage of the tie cover. -/
theorem cutoff (v : Small E) (u : ∀ r, ¬AllOpen E r → Single p R r) (n k : N M) :
    ∃ h, ∀ r, stage E k h r ∨ ∀ i, i < n → safe p R T r i < h := by
  let P := fun w => ∀ r, InCyl r w →
    stage E k (lo w) r ∨ ∀ i, i < n → ∃ j, j < lo w ∧ Hits p (data R r) (cp i j)
  obtain ⟨U,b⟩ := mark_set (M:=M) (fun _ w => P w) (by
    apply allR
    let r := RV.view (V.last (base M))
    let w := (Num.norm (V.root M)).hi.up
    apply D.imp (inCylD r w)
    apply D.or (stageD (RV.const _) (Num.const _) w.lo r)
    apply D.allN
    let i := Num.norm (V.last (base M).up)
    apply D.imp (i.lt (Num.const _))
    apply D.exN
    let j := Num.norm (V.last (base M).up.up)
    exact (j.lt w.lo.up.up).and (hitsD p (dataD R r.up.up) (i.up.cp j)))
  have full (r : Real M) : OpenAt U 0 r := by
    by_cases e : AllOpen E r
    · obtain ⟨m,l⟩ := (covered E r k).mp (e k)
      refine ⟨_,(b _ _).mpr ?_,own r m⟩
      intro y a
      rw [Cyl,lo_tab]
      exact .inl (stageL E k m r _ (agreeCyl a) l)
    let f := indexAt p R r
    have t : Inside f := graph_exists (indexD p R (RV.const _) (Num.norm (V.root M)))
    obtain ⟨z,a⟩ := finite_bound t n
    have y : Overt (fun x => ∀ i, i < n → Hits p (data R x) (cp i (f i))) :=
      OpenMass.finite_open (P:=fun i x => Hits p (data R x) (cp i (f i)))
        (fun i x => hitsD p (dataD R x) (i.cp ((FnV.fixed t).call i))) (fun _ => hits_open _ _ _) n
    obtain ⟨m,l⟩ := y r (fun i _ => (index_spec (u r e) _ _).mpr rfl)
    refine ⟨_,(b _ _).mpr ?_,own r (S (plus m z))⟩
    intro s o
    rw [Cyl,lo_tab]
    exact .inr (fun i j => ⟨f i,ltS.mpr (ll (a i j) (leQ _ _)),
      l s ((agreeCyl o).mono (ll (leP _ _) (.inr (next _)))) i j⟩)
  obtain ⟨W,t⟩ := mark_set (M:=M) (fun _ w => lo w = 0)
    ((Num.norm (V.root M)).hi.lo.eq (Num.const 0))
  obtain ⟨h,a⟩ := finite_cover (U:=W) (V:=U) (m:=0) (fun r _ => full r)
  refine ⟨h,fun r => ?_⟩
  have o : lo (Cyl r 0) = 0 := by rw [Cyl,lo_tab]
  obtain ⟨w,l,c,s⟩ := a r ⟨_,.inl o,(t _ _).mpr o,own r 0⟩
  rcases (b _ _).mp c r s with i|i
  · exact .inl (stage_mono l r i)
  refine .inr (fun j e => ?_)
  obtain ⟨q,z,y⟩ := i j e
  rw [safe_hits (consistency v u) y]
  exact tll z l

end RR.Internal.Rounding
