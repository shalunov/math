import IUS73Piece
/-! Turn failure of a particular program to witness equal output classes
into a finite prefix test with an arbitrarily small exceptional budget. -/
open IU16410 IU823FO IU881 IU821FO IU873 Classical
noncomputable section
namespace IU873Support
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5600000
set_option maxRecDepth 5200
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M} {x y z : Γ → Real M}
variable {I a H : M.obj} {b : Real M}

variable {W C : Real M} {Q R : M.obj} {p n m j₀ : N M}

def away (W C : Real M) (p : N M) (Q : M.obj) (t : Real M) :=
  OpenAt W 0 (arrayTape t) ∨ OpenAt W 0 (pairMix Q t) ∨
    clash C p (arrayTape t) (pairMix Q t)

theorem awayD (W C : Real M) (u : Num A i) {q : Γ → M.obj} (v : V A q) (t : RV A x) :
    D A fun a => away W C (i a) (q a) (x a) := by
  let z := (evenSlots M).sampleV t
  let r := pairV v t
  apply D.or (openD (RV.const _) (Num.const _) z)
  apply D.or (openD (RV.const _) (Num.const _) r)
  apply D.exN; apply D.exN
  let h := (Num.norm (V.last A)).up.cp (Num.norm (V.last A.up))
  exact (openD (RV.const _) ((Num.const 0).cp h) z.up.up).and
    (openD (RV.const _) (u.up.up.s.cp h) r.up.up)

def seen (W C : Real M) (p : N M) (Q : M.obj) (n : N M) (t : Real M) :=
  stage W 0 n (arrayTape t) ∨ stage W 0 n (pairMix Q t) ∨
  ∃ i v, stage C (cp 0 (cp i v)) n (arrayTape t) ∧ stage C (cp (S p) (cp i v)) n (pairMix Q t)

theorem seenD (W C : Real M) (u : Num A i) {q : Γ → M.obj} (v : V A q) (l : Num A j)
    (t : RV A x) : D A fun a => seen W C (i a) (q a) (j a) (x a) := by
  let z := (evenSlots M).sampleV t
  let r := pairV v t
  apply D.or (stageD (RV.const _) (Num.const _) l z)
  apply D.or (stageD (RV.const _) (Num.const _) l r)
  apply D.exN; apply D.exN
  let h := (Num.norm (V.last A)).up.cp (Num.norm (V.last A.up))
  exact (stageD (RV.const _) ((Num.const 0).cp h) l.up.up z.up.up).and
    (stageD (RV.const _) (u.up.up.s.cp h) l.up.up r.up.up)

theorem seen_away (t : Real M) : away W C p Q t ↔ ∃ n, seen W C p Q n t := by
  constructor
  · rintro (v|v|⟨i,u,f,g⟩)
    · obtain ⟨n,h⟩ := (covered _ _ _).mp v
      exact ⟨n,.inl h⟩
    · obtain ⟨n,h⟩ := (covered _ _ _).mp v
      exact ⟨n,.inr (.inl h)⟩
    obtain ⟨n,h⟩ := (covered _ _ _).mp f
    obtain ⟨m,r⟩ := (covered _ _ _).mp g
    exact ⟨plus n m,.inr (.inr ⟨i,u,stage_mono (leP _ _) _ h,stage_mono (leQ _ _) _ r⟩)⟩
  rintro ⟨_,h|h|⟨i,u,f,g⟩⟩
  · exact .inl (stage_open _ h)
  · exact .inr (.inl (stage_open _ h))
  exact .inr (.inr ⟨i,u,stage_open _ f,stage_open _ g⟩)

theorem seen_mono (l : n ≤ m) (t : Real M) : seen W C p Q n t → seen W C p Q m t := by
  rintro (v|v|⟨i,u,f,g⟩)
  · exact .inl (stage_mono l _ v)
  · exact .inr (.inl (stage_mono l _ v))
  exact .inr (.inr ⟨i,u,stage_mono l _ f,stage_mono l _ g⟩)

def sameMask (Q R : M.obj) (n : N M) :=
  ∀ i : N M, i < n → (M.mem i.v Q ↔ M.mem i.v R)

theorem seen_transfer {t u : Real M} (h : sameMask Q R n) (e : Agree t u (ev n)) :
    seen W C p Q n t → seen W C p R n u := by
  have r := read_even e
  have g : Agree (pairMix Q t) (pairMix R u) n := by
    intro i l
    rw [pairMix,pairMix,mix_bit,mix_bit,h i l,r i l,read_odd e i l]
  rintro (v|v|⟨i,w,f,a⟩)
  · exact .inl (stageL _ _ _ _ _ r v)
  · exact .inr (.inl (stageL _ _ _ _ _ g v))
  exact .inr (.inr ⟨i,w,stageL _ _ _ _ _ r f,stageL _ _ _ _ _ g a⟩)

def budget (W C : Real M) (p j : N M) (Q : M.obj) (n : N M) :=
  ∃ E, Bound E j ∧ ∀ t, OpenAt E j t ∨ seen W C p Q n t

theorem budgetD (W C : Real M) (u : Num A i) (w : Num A k) {q : Γ → M.obj}
    (v : V A q) (l : Num A j) : D A fun a => budget W C (i a) (k a) (q a) (j a) := by
  apply D.exR
  let e := RV.view (V.last A)
  apply D.and (boundD e w.up)
  apply IU881.allR
  let t := RV.view (V.last A.up)
  exact (openD e.up w.up.up t).or (seenD _ _ u.up.up v.up.up l.up.up t)

theorem budget_exists (ad : AD M) (g : Labels I a H W C) (h : ¬Full I a H Q)
    (p j : N M) : ∃ n, budget W C p j Q n := by
  have v : Fair M (away W C p Q) := by
    apply fair_mono (disjoint_of_not_full ad h)
    intro t e
    apply or_iff_not_imp_left.mpr; intro x
    apply or_iff_not_imp_left.mpr; intro y
    exact not_not.mp fun z => e ((collision g x y).mpr ⟨p,z⟩)
  obtain ⟨E,b,l⟩ := (fair_iff _).mp v j
  let F := fun n t => stage E j n t ∨ ∃ m, ev m ≤ n ∧ seen W C p Q m t
  have d : ChoiceDef M F := by
    intro Δ A i x n t
    apply D.or (stageD (RV.const _) (Num.const _) n t)
    apply D.exN
    let m := Num.norm (V.last A)
    exact ((m.add m).le n.up).and (seenD _ _ (Num.const p) (V.const Q) m t.up)
  obtain ⟨n,u⟩ := compact_test d (by
    intro n t u e
    rintro (w|⟨m,q,r⟩)
    · exact .inl (stageL _ _ _ _ _ e w)
    exact .inr ⟨m,q,seen_transfer (fun _ _ => Iff.rfl) (e.mono q) r⟩)
    (by
      intro i j l t
      rintro (w|⟨m,q,r⟩)
      · exact .inl (stage_mono l _ w)
      exact .inr ⟨m,ll q l,r⟩)
    (by
      intro t
      by_cases e : away W C p Q t
      · obtain ⟨m,q⟩ := (seen_away _).mp e
        exact ⟨_,.inr ⟨m,refl _,q⟩⟩
      obtain ⟨m,q⟩ := (covered _ _ _).mp (l _ e)
      exact ⟨m,.inl q⟩)
  refine ⟨n,E,b,fun t => ?_⟩
  rcases u t with w|⟨m,q,r⟩
  · exact .inl (stage_open _ w)
  exact .inr (seen_mono (ll (leP _ _) q) _ r)

theorem budget_transfer (v : budget W C p j₀ Q n) (h : sameMask Q R n) :
    Thin (fun t => ¬away W C p R t) j₀ := by
  obtain ⟨E,b,l⟩ := v
  exact ⟨E,b,fun t r => (l t).resolve_right fun e =>
    r ((seen_away _).mpr ⟨n,seen_transfer h (fun _ _ => rfl) e⟩)⟩

end IU873Support
