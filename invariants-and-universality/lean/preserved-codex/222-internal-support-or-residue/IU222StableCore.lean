import IU222WordTests

open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4800

variable {P : Real M → Prop} {T : N M → Real M → Prop}

/-- Simultaneous relative openness of every member of an internal
sequence on a compact subdomain of P. The loss is measured in the
original dyadic cover predicate. -/
theorem open_core (ad : AD M) (p : Region M P) (d : ChoiceDef M T) (k : N M) :
    ∃ W : Real M, ∃ H : M.obj, Thin (fun r => P r ∧ OpenAt W 0 r) k ∧
      ∀ r, ¬OpenAt W 0 r → P r ∧ ∀ i, T i r ↔ Env M H i r := by
  let Q := fun i U => Envelop (T i) U ∧
    Thin (fun r => OpenAt U 0 r ∧ ¬T i r) (plus (S k) (S i))
  have q : ChoiceDef M Q := by
    intro Γ A i x b c
    let y := RV.view (V.last A)
    let z := RV.view (V.last A.up)
    exact (allR ((d b.up y).imp (openD c.up (Num.const _) y))).and
      (thinD ((Num.const _).add b.s)
        ((openD c.up.up (Num.const _) z).and (d b.up.up z).neg))
  obtain ⟨H,h⟩ := real_choice ad q
    (fun i => outer ad (P:=T i) (fun x => d (Num.const _) x) _)
  let E := fun i r => Env M H i r ∧ ¬T i r
  have e : ChoiceDef M E := fun i r => (envD H i r).and (d i r).neg
  have err := thin_sum (k:=S k) ad e (fun i => (h i).2)
  let B := fun r => ¬P r ∨ ∃ i, E i r
  have b : Region M B := by
    intro Γ A x a
    apply D.or (p a).neg
    apply D.exN
    exact e (Num.norm (V.last _)) a.up
  obtain ⟨W,w,t⟩ := outer ad b (S k)
  refine ⟨W,H,(err.either t).sub ?_,fun r u => ⟨?_,fun i => ⟨(h i).1 r,?_⟩⟩⟩
  · rintro r ⟨v,j⟩
    by_cases z : ∃ i, E i r
    · exact .inl z
    exact .inr ⟨j,fun y => z (y.resolve_left (not_not.mpr v))⟩
  · exact byContradiction fun z => u (w r (.inl z))
  exact fun z => byContradiction fun q => u (w r (.inr ⟨i,z,q⟩))

def SignalD (M : Model.{u}) (Y : Real M → Real M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {r : Γ → Real M}, RV A r → RV A (fun t => Y (r t))

def IndexD (M : Model.{u}) (J : Real M → N M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {r : Γ → Real M}, RV A r → Num A (fun t => J (r t))

variable {Y : Real M → Real M} {J : Real M → N M}

def StableOn (W : Real M) (Q : Real M → Prop) :=
  ∀ r, ¬OpenAt W 0 r → Q r → ∃ n, ∀ s, ¬OpenAt W 0 s → Agree r s n → Q s

theorem stable_core (ad : AD M) (p : Region M P) (f : SignalD M Y)
    (g : IndexD M J) (k : N M) :
    ∃ W : Real M, Thin (fun r => P r ∧ OpenAt W 0 r) k ∧
      (∀ r, ¬OpenAt W 0 r → P r) ∧
      (∀ i b, StableOn W (fun r => bit (Y r) i = b)) ∧
      ∀ j, StableOn W (fun r => J r = j) := by
  let T := fun w r =>
    if lo w = 0 then J r = hi w else bit (Y r) (lo (hi w)) = hi (hi w)
  have d : ChoiceDef M T := by
    intro Γ A i x b c
    exact (((b.lo.eq (Num.const 0)).and ((g c).eq b.hi)).or
      ((b.lo.eq (Num.const 0)).neg.and ((bitD (f c) b.hi.lo).eq b.hi.hi))).congr
      (fun t => by unfold T; split <;> simp [*])
  obtain ⟨W,H,t,u⟩ := open_core ad p d k
  have s (i) : StableOn W (T i) := by
    intro r a l
    obtain ⟨n,v⟩ := openO _ _ _ (((u _ a).2 i).mp l)
    exact ⟨n,fun z b h => ((u _ b).2 i).mpr (v _ h)⟩
  refine ⟨W,t,fun _ a => (u _ a).1,fun i b => ?_,fun j => ?_⟩
  · simpa only [T,lo_cp,hi_cp,ite_eq_right nz] using s (cp 1 (cp i b))
  simpa only [T,lo_cp,hi_cp,ite_true] using s (cp 0 j)

def Conflict (W : Real M) (Y : Real M → Real M) (J : Real M → N M) (n : N M)
    (r : Real M) := ¬OpenAt W 0 r ∧
  ∃ s, ¬OpenAt W 0 s ∧ Agree (Y r) (Y s) n ∧ ¬J r = J s

theorem conflictD (W : Real M) (f : SignalD M Y) (g : IndexD M J) :
    ChoiceDef M (Conflict W Y J) := by
  intro Γ A i r b a
  apply D.and (openR _ _ a).neg
  apply D.exR
  let z := RV.view (V.last A)
  exact (openR _ _ z).neg.and
    ((agreeD (f a.up) (f z) b.up).and ((g a.up).eq (g z)).neg)

theorem conflict_down (W : Real M) (Y : Real M → Real M) (J : Real M → N M) :
    AntitoneR (Conflict W Y J) := by
  rintro i j l r ⟨a,s,b,e,t⟩
  exact ⟨a,s,b,e.mono l,t⟩

/-- An arbitrarily close competing record with a different index
forces an actual collision on the compact piece. -/
theorem conflict_limit {W : Real M} {r : Real M} (f : SignalD M Y) (g : IndexD M J)
    (v : ∀ i b, StableOn W (fun r => bit (Y r) i = b))
    (t : ∀ j, StableOn W (fun r => J r = j))
    (bad : ∀ n, Conflict W Y J n r) :
    ∃ z, ¬OpenAt W 0 z ∧ Y r = Y z ∧ ¬J r = J z := by
  let L := fun n z => ∃ s, ¬OpenAt W 0 s ∧ Agree z s n ∧
    Agree (Y r) (Y s) n ∧ ¬J r = J s
  have d : ChoiceDef M L := by
    intro Γ A i x b a
    apply D.exR
    let s := RV.view (V.last A)
    exact (openR _ _ s).neg.and ((agreeD a.up s b.up).and
      ((agreeD (RV.const _) (f s) b.up).and ((Num.const _).eq (g s)).neg))
  have a : AntitoneR L := by
    rintro i j l z ⟨s,u,e,h,y⟩
    exact ⟨s,u,e.mono l,h.mono l,y⟩
  have b (n) : Local n (L n) := by
    rintro x y e ⟨s,u,q,h,j⟩
    exact ⟨s,u,fun i l => (e i l).symm.trans (q i l),h,j⟩
  obtain ⟨z,c⟩ := nested d a b (fun n => by
    obtain ⟨_,s,u,p,q⟩ := bad n
    exact ⟨s,s,u,fun _ _ => rfl,p,q⟩)
  have w : ¬OpenAt W 0 z := by
    intro o
    obtain ⟨n,h⟩ := openO _ _ z o
    obtain ⟨s,j,e,_⟩ := c n
    exact j (h s e)
  refine ⟨z,w,Real.by_bit fun i => ?_,?_⟩
  · obtain ⟨n,h⟩ := v i _ z w rfl
    obtain ⟨s,u,e,q,_⟩ := c (plus n (S i))
    exact (q i (tll (next _) (leQ _ _))).trans (h s u (e.mono (leP _ _)))
  obtain ⟨n,h⟩ := t _ z w rfl
  obtain ⟨s,u,e,_,q⟩ := c n
  exact fun a => q (a.trans (h s u e).symm)

end IU222FO.Decode
