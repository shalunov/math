import IU4102GluedOpen
import IU4102BoardSections
import IU4101ZeroPrefix

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU311Internal IU4101RawPayload
open IU4101BottomBoard IU4101ZeroPrefix Classical
noncomputable section
namespace IU4102.Native
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instRosterMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {X Y B T x y f g p q z₀ d v j k i a w I z o e N₀ h c₀ c₁ p₀ p₁ e₀ e₁ q₀ q₁ V₀ V₁ : M.obj}

def rosterArray (B : M.obj) :=
  IU311Internal.tab M M.omega (fun i => (IU4101ProductRows.zeroEncode (read M B i)).v)

theorem rosterArray_code {B : Γ → M.obj} (db : V A B) :
    V A (fun t => rosterArray (B t)) :=
  vTab (V.const M.omega) (FnV.rd (db.up.rd (V.last A))).tape.v

theorem rosterArray_spec (B : M.obj) : ArrayOn M M.omega (rosterArray B) ∧
    ∀ i, M.mem i M.omega → read M (rosterArray B) i =
      (IU4101ProductRows.zeroEncode (read M B i)).v := by
  obtain ⟨g,r⟩ := IU311Internal.tab_spec M.omega (FnV.rd ((V.const B).rd (V.root M))).tape.v
  exact ⟨⟨g,fun i hi => (real_iff _ _).mpr ⟨_,r i hi⟩⟩,r⟩

theorem rosterArray_onto (arr : ArrayOn M M.omega y) :
    ∃ B, RealRoster M.omega B ∧ rosterArray B = y := by
  obtain ⟨c,_,r⟩ := map_exists M.omega ((V.const y).rd (Num.norm (V.root M)).pred.v)
  obtain ⟨gc,read'⟩ := bottom_roster_actual c
  refine ⟨_,gc,On.ext (rosterArray_spec _).1.1 arr.1 ?_⟩
  intro i hi
  let l : N M := ⟨i,hi⟩
  have eq : read M c (S l).v = read M y l.v := by rw [r _ (S l).ok,asN_v,pred_s]
  obtain ⟨v,e⟩ := (real_iff _ _).mp (arr.2 i hi)
  rw [(rosterArray_spec _).2 i hi,read_old gc (read' l),bottomDatum,encode_bottom_datum,eq]
  change (view M (read M y i)).v = _
  rw [e,view_eq]

theorem rosterArray_bit (H : IU4102.ZF M.obj) (gb : RealRoster M.omega B)
    (lx : IU4102.val B i x) (n : N M) :
    M.mem n.v (read M (rosterArray B) i) ↔ ¬ IU4102.void (read M x n.v) := by
  rw [(rosterArray_spec _).2 i (IU4103.typed gb lx).1,read_old gb lx]
  have ins : Inside (IU823FO.val M x) :=
    graph_exists ((FnV.rd (V.const x)).call (Num.norm (V.root M)))
  rw [IU4101ProductRows.zeroEncode,ins.spec.2]
  have gx := (IU4103.typed gb lx).2
  unfold IU823FO.val
  rcases (IU4103.typed gx (legal_read_old gx n.ok)).2 with vz|⟨u,zu,su⟩
  · rw [IU4103.emptyEq H vz M.empty_spec,show asN M M.empty = (0 : N M) from asN_v 0]
    exact iff_of_false (fun h => h rfl) (fun h => h M.empty_spec)
  have eq : read M x n.v = (1 : N M).v := by
    cases IU4103.emptyEq H zu M.empty_spec
    exact M.ext _ _ fun r => (su r).trans (IU633FO.succMem (i:=(0 : N M)) (x:=r)).symm
  exact iff_of_true (by rw [eq,asN_v]; exact nz) (fun h => h _ (IU4103.succMem su))

theorem rosterArray_cylinder (H : IU4102.ZF M.obj) (gb : RealRoster M.omega B) (gt : RealRoster M.omega T)
    (c : M.obj) (hc : M.sub c M.omega) (n : N M) :
    cylinder M c n (rosterArray B) (rosterArray T) ↔ SameStrips c n.v B T := by
  constructor
  · intro near l x y lc lx ly m v mn
    let j : N M := ⟨m,bounded_nat n _ mn⟩
    have gx := (IU4103.typed gb lx).2
    have gy := (IU4103.typed gt ly).2
    have x' := legal_read_old gx j.ok
    have y' := legal_read_old gy j.ok
    have eq := (rosterArray_bit H gb lx j).symm.trans ((near l lc j mn).trans (rosterArray_bit H gt ly j))
    have same := bitDetermined H (IU4103.typed gx x').2 (IU4103.typed gy y').2 (by simpa using not_congr eq)
    rw [same] at x'
    exact ⟨fun mv => IU4103.unique gx x' mv ▸ y',fun mv => IU4103.unique gy y' mv ▸ x'⟩
  intro same i hi j hj
  obtain ⟨x,ix⟩ := IU4103.total gb (hc i hi)
  obtain ⟨y,iy⟩ := IU4103.total gt (hc i hi)
  have gx := (IU4103.typed gb ix).2
  have gy := (IU4103.typed gt iy).2
  rw [rosterArray_bit H gb ix j,rosterArray_bit H gt iy j,
    read_old gy ((same _ _ _ hi ix iy _ _ hj).mp (legal_read_old gx j.ok))]

theorem rosterArray_inj (H : IU4102.ZF M.obj) (gb : RealRoster M.omega B) (gt : RealRoster M.omega T)
    (i j : M.obj) (hi : M.mem i M.omega) (hj : M.mem j M.omega)
    (same : read M (rosterArray B) i = read M (rosterArray T) j) :
    read M B i = read M T j := by
  have gx := (IU4103.typed gb (legal_read_old gb hi)).2
  have gy := (IU4103.typed gt (legal_read_old gt hj)).2
  apply IU4101TargetRows.old_graph_eq_read H gx gy
  intro l hl
  let n : N M := ⟨l,hl⟩
  have ex := rosterArray_bit H gb (legal_read_old gb hi) n
  have ey := rosterArray_bit H gt (legal_read_old gt hj) n
  rw [same] at ex
  exact bitDetermined H (IU4103.typed gx (legal_read_old gx hl)).2
    (IU4103.typed gy (legal_read_old gy hl)).2 (by simpa using not_congr (ex.symm.trans ey))

#print axioms rosterArray_onto
#print axioms rosterArray_spec
#print axioms rosterArray_cylinder
#print axioms rosterArray_inj
end IU4102.Native
