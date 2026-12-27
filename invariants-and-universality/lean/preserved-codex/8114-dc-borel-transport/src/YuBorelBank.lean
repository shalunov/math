import YuGraphForms

open IU16410 IU823FO IU821FO IU8111 IU8111DC
noncomputable section
namespace IU8114.Transport
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5200
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M} {B : Basis C}
variable {P Q : M.obj → Prop} {x y : M.obj → Real M}
variable {i j : Γ → N M} {a : Γ → M.obj}

open Oracle
variable {r : Γ → Real M} {k : Γ → N M}
def entries (x : Real M) (i : N M) := Register x (lo i) (hi i)
def bank := form (M:=M) entries

theorem entriesD : RuleIn (M:=M) entries := by
  intro Γ A r i x n
  apply D.exN
  let e := Num.norm (V.last A)
  let j := n.lo.up.add e.s
  exact (e.lt n.hi.lo.up).and ((paidD x.up e j n.hi.lo.up).and
    (finiteD x.up e j n.hi.lo.up (sampleD n.hi.up)))

theorem bank_registration (x : Real M) (j w : N M) :
    Mark (bank x) j w ↔ Register x j w :=
  bit_one.symm.trans ((form_bit entriesD _ _).trans (by rw [entries,lo_cp,hi_cp]))

theorem bank_map (dc : DC M) : RealMap (bank (M:=M)) := by
  apply form_map entriesD
  intro i
  apply whole
  let l := lo i
  let w := hi i
  let p := fun e z => e < lo w ∧ Paid (view M z) e (plus l (S e)) (lo w) ∧
    Seen (view M z) e (plus l (S e)) (lo w) (sample w)
  have d : FamilyD p := by
    intro Γ A i a e t
    let j := (Num.const l).add e.s
    exact (e.lt (Num.const _)).and ((paidD (RV.view t) e j (Num.const _)).and
      (finiteD (RV.view t) e j (Num.const _) (RV.const _)))
  apply someN dc d
  intro e
  let j := plus l (S e)
  apply Visible.both (fixed dc _ _)
  apply Visible.both _ ((input dc).seen dc (constant dc _ (sample w)) e j (lo w))
  apply (input dc).local_test dc (R:=fun x => Paid x e j (lo w)) (n:=plus (S j) (lo w))
    (fun t => paidD t (Num.const _) (Num.const _) (Num.const _))
  intro x y h
  simp only [Paid,seen_eq e j (lo w) h,imp_self]

theorem bank_spec (x : Real M) :
    TLe (bank x) x ∧ Bank x (bank x) ∧ Budget (bank x) ∧ CE x (bank x) ∧
    Cap (bank x) 1 1 ∧ (∀ e, Test x e → ∀ j y,
      LevelOpen x e (plus j (S e)) y → OpenAt (bank x) j y) ∧
    ∀ y, ¬OpenAt (bank x) 0 y → MartinLof x y := by
  obtain ⟨U,t,h⟩ := Oracle.build x
  have r : bank x = U := by
    apply Real.by_bit
    intro i
    rw [bit_eq,bank,form_bit entriesD,bit_one]
    have q := h (lo i) (hi i)
    unfold Mark at q
    rw [pair_total] at q
    exact q.symm
  have p : Bank x (bank x) := fun w => (bank_registration x 0 w).trans (by
    simp only [Register,Oracle.Fits,zp,Kept,Affordable,Oracle.population])
  have a : TLe (bank x) x := r.symm ▸ t
  exact ⟨a,p,all_bounds (bank_registration x),CE_bank a p,half p,
    fun _ => includes (bank_registration x),fun _ v => native_random (avoided p v)⟩

theorem TapeMap.reached (dc : DC M) (u : TapeMap B x) (k a : N M) :
    Visible B (fun z => ∃ n, Reaches (x z) 0 k a n) :=
  someN dc (R:=fun n z => Reaches (x z) 0 k a n)
    (fun n z => reachesD (u.defn z) (Num.const _) (Num.const _) (Num.const _) n)
    (u.reaches dc k a)

theorem digit_code (dc : DC M) (k a : N M) :
    Coded (cant M) (fun x => a = lower (bank x) k) := by
  let u := (input dc).comp dc (bank_map dc)
  apply whole
  apply least_index dc (R:=fun b z => Grid (bank (view M z)) k b)
  · exact fun b t => gridD (u.defn t) (Num.const _) b
  exact fun b => (u.reached dc k b).both (u.reached dc k (S b)).neg

theorem bank_admissible (c x : Real M) :
    Admissible (Program.after c x) (bank x) ∧ Cap (bank x) (S 1) (ev 1) := by
  obtain ⟨_,_,_,h,b,_⟩ := bank_spec x
  have t : TLe (jump x) (Program.after c x) := jump_mono (join_l _ _)
  obtain ⟨d,v,w⟩ := jump_names h
  obtain ⟨u,p,q⟩ := h
  exact ⟨⟨⟨u,Computes.trans ((le_jump x).trans t) p,q⟩,d,Computes.trans t v,w⟩,refine_cap b⟩

end IU8114.Transport
