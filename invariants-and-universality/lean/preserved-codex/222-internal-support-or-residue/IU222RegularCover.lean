import IU222ZeroOne

open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4800

variable {P : Real M → Prop} {F : N M → Real M → Prop}

theorem thinD {Q : Γ → Real M → Prop} {k : Γ → N M} (b : Num A k)
    (q : D A.up.up (fun t => Q t.1.1 (view M t.2))) :
    D A (fun t => Thin (Q t) (k t)) := by
  apply D.exR
  let v := RV.view (V.last A)
  exact (boundD v b.up).and (allR (q.imp
    (openD v.up b.up.up (RV.view (V.last A.up)))))

theorem relax {k j : N M} (t : Thin P k) (e : j ≤ k) : Thin P j := by
  obtain ⟨E,h,g⟩ := t
  obtain ⟨B,u⟩ := mark_set (fun _ w => Mark E k w)
    (markD (RV.const _) (Num.const _) (Num.norm (V.root M)).hi)
  refine ⟨B,(bound_iff _ _).mpr ?_,fun x hx => ?_⟩
  · intro n
    have eq : IU821FO.Hit B j n = IU821FO.Hit E k n := by
      funext i; simp only [IU821FO.Hit,u]
    rw [charge,eq]
    have a := (bound_iff _ _).mp h n
    obtain ⟨l,r⟩ := IU821FO.apart e
    change stretch (charge E k n) j ≤ pow n
    generalize charge E k n = w at a ⊢
    rw [r,stretch_assoc] at a
    have inc (b d : N M) : b ≤ stretch b d := by
      apply D.ind (r:=fun d => b ≤ stretch b d) _ _ _ d
      · exact (Num.const _).le (stretchD (Num.const _) (Num.norm (V.root M)))
      · rw [stretch_zero]; exact refl _
      · intro i ih; rw [stretch_s]; exact ll ih (leP _ _)
    exact ll (inc _ _) a
  obtain ⟨w,c,t⟩ := g x hx
  exact ⟨w,(u _ _).mpr c,t⟩

def Envelop (P : Real M → Prop) (U : Real M) :=
  ∀ x, P x → OpenAt U 0 x

theorem envelopD (d : Region M P) : Region M (Envelop P) := by
  intro Γ A x a
  apply allR
  let t := RV.view (V.last A)
  exact (d t).imp (openD a.up (Num.const _) t)

theorem excess {U V : Real M} {k : N M}
    (o : Optimal (Envelop P) k U) (v : Envelop P V) :
    Thin (fun x => OpenAt U 0 x ∧ ¬OpenAt V 0 x) k := by
  obtain ⟨W,t,h⟩ := shrink U 0 0 (openR V 0) (openO V 0)
  have w : Envelop P W := fun x hx => (h x).mpr ⟨o.1 x hx,v x hx⟩
  exact (approximate_thin o w t).sub fun x a => ⟨a.1,fun z => a.2 ((h x).mp z).2⟩

/-- Simultaneous outer approximation on the model's own dyadic scale.
The intersection of optimal envelopes contains no positive closed set
disjoint from P. Successive losses, including nonstandard stages, are
charged to a single geometrically summable budget. -/
theorem outer (ad : AD M) (d : Region M P) (k : N M) :
    ∃ U : Real M, Envelop P U ∧ Thin (fun x => OpenAt U 0 x ∧ ¬P x) k := by
  let r := fun i => plus (S k) (S i)
  obtain ⟨B,b⟩ := all_open M
  obtain ⟨G,g⟩ := optimize (F:=fun _ => Envelop P) (r:=r) ad
    (fun _ x => envelopD d x) (graph_exists ((Num.const _).add (Num.norm (V.root M)).s))
    (fun _ => ⟨B,fun _ _ => b _⟩)
  let T := fun x => Residual M G x ∧ ¬P x
  have null : Vanishes T := by
    apply byContradiction
    intro bad
    obtain ⟨W,l,w,h⟩ := inner ad (P:=T)
      (fun x => (residualR _ G x).and (d x).neg) bad
    have v : Envelop P W := fun x hx => byContradiction fun q => (h _ q).2 hx
    apply (large_iff _ _).mp w
    have opt : Optimal (Envelop P) (r l) (entry M G l) := g l
    exact (relax (excess opt v) (ll (.inr (next l)) (leQ _ _))).sub
      (fun x hx => ⟨(h x hx).1 l,hx⟩)
  let D := fun i x => Env M G i x ∧ ¬ Env M G (S i) x
  have ds : Thin (fun x => ∃ i, D i x) (S k) :=
    thin_sum ad (fun i x => (envD G i x).and (envD G i.s x).neg)
      (fun i => excess (g i) (g (S i)).1)
  refine ⟨_,(g 0).1,(ds.either (null _)).sub ?_⟩
  rintro x ⟨hx,hp⟩
  by_cases t : Residual M G x
  · exact .inr ⟨t,hp⟩
  obtain ⟨i,q⟩ := Machine.least (P:=fun i => ¬Env M G i x)
    (envD G (Num.norm (V.root M)) (RV.const _)).neg (not_forall.mp t)
  rcases casesN i with rfl | ⟨j,rfl⟩
  · exact (q.1 hx).elim
  exact .inl ⟨j,not_not.mp (q.2 _ (next _)),q.1⟩


/-- Continuity at the empty set, with internal indices and without a
sequence of arbitrary ambient choices of compact sets. -/
theorem shrink_to_empty (ad : AD M) (d : ChoiceDef M F) (a : AntitoneR F)
    (h : ∀ x, ¬∀ i, F i x) (k : N M) : ∃ n, Thin (F n) k := by
  let T := fun i U => Envelop (fun x => ¬F i x) U ∧
    Thin (fun x => OpenAt U 0 x ∧ ¬¬F i x) (plus k (S i))
  have td : ChoiceDef M T := by
    intro Γ A i x b c
    let y := RV.view (V.last A)
    let z := RV.view (V.last A.up)
    exact (allR ((d b.up y).neg.imp (openD c.up (Num.const _) y))).and
      (thinD ((Num.const _).add b.s)
        ((openD c.up.up (Num.const _) z).and (d b.up.up z).neg.neg))
  obtain ⟨G,g⟩ := real_choice ad td
    (fun i => outer ad (P:=fun x => ¬F i x) (fun x => (d (Num.const _) x).neg) _)
  let R := fun n x => ∀ i, i < n → ¬stage (entry M G i) 0 n x
  have r : Screen R := by
    refine ⟨?_,fun i j l x p t u v => p t (tll u l) (stage_mono l _ v),?_⟩
    · intro Γ A i x b c
      apply D.allN
      let t := Num.norm (V.last A)
      exact (t.lt b.up).imp (stageD (entryD (V.const _) t) (Num.const _) b.up c.up).neg
    exact fun n x y e p i t => (stageL _ _ _).neg _ _ e (p i t)
  have no : ¬∀ n, ∃ x, R n x := by
    intro bad
    obtain ⟨x,hx⟩ := nested r.1 r.2.1 r.2.2 bad
    apply h x
    intro i
    apply byContradiction; intro ne
    obtain ⟨m,u⟩ := (covered _ _ _).mp ((g i).1 x ne)
    exact hx (plus (S i) m) i (tll (next _) (leP _ _)) (stage_mono (leQ _ _) _ u)
  obtain ⟨n,p⟩ := not_forall.mp no
  let L := fun i x => Env M G i x ∧ ¬¬F i x
  have s : Thin (fun x => ∃ i, L i x) k :=
    thin_sum ad (fun i x => (envD G i x).and (d i x).neg.neg) (fun i => (g i).2)
  refine ⟨n,s.sub ?_⟩
  intro x hx
  apply byContradiction; intro bad
  exact p ⟨x,fun i hi y => bad ⟨i,stage_open _ y,not_not.mpr (a _ _ (.inr hi) _ hx)⟩⟩

theorem shrink_to_null (ad : AD M) (d : ChoiceDef M F) (a : AntitoneR F)
    (h : Vanishes (fun x => ∀ i, F i x)) (k : N M) : ∃ n, Thin (F n) k := by
  obtain ⟨E,b,e⟩ := h (S k)
  let T := fun i x => F i x ∧ ¬ OpenAt E (S k) x
  obtain ⟨n,t⟩ := shrink_to_empty ad (F:=T)
    (fun i x => (d i x).and (openR _ _ x).neg)
    (fun i j l x v => ⟨a i j l x v.1,v.2⟩)
    (fun x v => (v 0).2 (e x (fun i => (v i).1))) (S k)
  have o : Thin (OpenAt E (S k)) (S k) := ⟨E,b,fun _ => id⟩
  exact ⟨n,(o.either t).sub fun x hx =>
    if q : OpenAt E (S k) x then .inl q else .inr ⟨hx,q⟩⟩

end IU222FO.Decode
