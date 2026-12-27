import YuOverlap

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

variable {F G : N M → Real M → Real M} {f g : Real M → Real M} {k : N M}
variable {R : N M → Real M → Real M → Prop}

def Fields (F : N M → Real M → Real M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {r : Γ → Real M},
    Num A i → RV A r → RV A (fun z => F (i z) (r z))

def Brackets (P : Real M → Real M → Prop) (k : N M) (f g : Real M → Real M) :=
  ∀ x, Band (f x) (g x) k ∧ ∀ y, (P x y → OpenAt (f x) 0 y) ∧ (¬P x y → OpenAt (g x) 0 y)

def Regular (P : Real M → Real M → Prop) :=
  ∀ k, ∃ f g, RealMap f ∧ RealMap g ∧ Brackets P k f g

theorem length_cyl (r : Real M) (n : N M) : lo (Cyl r n) = n := by rw [Cyl,lo_tab]

theorem union_stages (dc : DC M) (a : Fields F) (b : ∀ i, RealMap (F i)) :
    ∃ f, RealMap f ∧ ∀ x n r, stage (f x) 0 n r ↔ ∃ i, i < n ∧ stage (F i x) 0 n r := by
  let p := fun x w => ∃ i, i < lo w ∧ stage (F i x) 0 (lo w) (sample w)
  have d : RuleIn p := by
    intro Γ A r w u v
    apply D.exN
    let i := Num.norm (V.last A)
    exact (i.lt v.lo.up).and (stageD (a i u.up) (Num.const _) v.lo.up (sampleD v.up))
  have c (w) : Coded (cant M) (fun x => p x w) := by
    apply whole
    apply someN dc (R:=fun i z => i < lo w ∧ stage (F i (view M z)) 0 (lo w) (sample w))
    · exact fun i z => (i.lt (Num.const _)).and
        (stageD (a i (RV.view z)) (Num.const _) (Num.const _) (RV.const _))
    exact fun i => (fixed dc _ _).both (((input dc).comp dc (b i)).stageAt dc _ _)
  obtain ⟨f,h,t⟩ := open_map d c
  refine ⟨f,h,fun x n r => ⟨?_,?_⟩⟩
  · rintro ⟨w,l,m,v⟩
    obtain ⟨i,e,u⟩ := (t x w).mp m
    exact ⟨i,tll e l,stage_mono l _ (stageL _ _ _ _ _ ((sample_mem w).same v) u)⟩
  rintro ⟨i,e,u⟩
  refine ⟨Cyl r n,by rw [length_cyl]; exact refl _, (t x _).mpr ⟨i,?_,?_⟩,own _ _⟩
  · rwa [length_cyl]
  rw [length_cyl]
  exact stageL _ _ _ _ _ (agreeCyl (sample_mem _)) u

def stopAt (f : Real M → Real M) (k : N M) (x : Real M) := minim (Near (f x) (S k))

theorem stop_spec (f : Real M → Real M) (k : N M) (x : Real M) :
    Near (f x) (S k) (stopAt f k x) :=
  (min_spec (P:=Near (f x) (S k)) (fun n => nearD (RV.const _) (Num.const _) n)
    (near_exists _ _)).1

theorem converse_open (dc : DC M) (a : Fields F) (b : ∀ i, RealMap (F i))
    (c : Fields G) (d : ∀ i, RealMap (G i)) (h : RealMap f) (k : N M) :
    ∃ g, RealMap g ∧ ∀ x w, Mark (g x) 0 w ↔
      (stopAt f k x ≤ lo w ∧ ¬stage (f x) 0 (stopAt f k x) (sample w)) ∨
      Leak (fun i => F i x) (fun i => G i x) (lo w) (sample w) := by
  apply open_map
  · intro Γ A x w r v
    let s := h.apply r
    have m : Num A (fun z => stopAt f k (x z)) :=
      minD (P:=fun z => Near (f (x z)) (S k)) (nearD s.up (Num.const _) (Num.norm (V.last A)))
    apply D.or ((m.le v.lo).and (stageD s (Num.const _) m (sampleD v)).neg)
    apply D.exN
    let i := Num.norm (V.last A)
    exact (i.lt v.lo.up).and ((stageD (a i r.up) (Num.const _) v.lo.up (sampleD v.up)).and
      (stageD (c i r.up) (Num.const _) v.lo.up (sampleD v.up)))
  intro w
  apply whole
  let s := (input dc).comp dc h
  apply Visible.either
  · exact least_read dc (R:=fun i z => Near (f (view M z)) (S k) i)
      (S₀:=fun i z => i ≤ lo w ∧ ¬stage (f (view M z)) 0 i (sample w))
      (fun i z => nearD (s.defn z) (Num.const _) i)
      (fun i z => (i.le (Num.const _)).and (stageD (s.defn z) (Num.const _) i (RV.const _)).neg)
      (s.near dc (S k)) (fun i => (fixed dc _ _).both (s.stageAt dc i _).neg)
  apply someN dc (R:=fun i z => i < lo w ∧ Both (F i (view M z)) (G i (view M z)) (lo w) (sample w))
  · exact fun i z => (i.lt (Num.const _)).and
      ((stageD (a i (RV.view z)) (Num.const _) (Num.const _) (RV.const _)).and
       (stageD (c i (RV.view z)) (Num.const _) (Num.const _) (RV.const _)))
  exact fun i => (fixed dc _ _).both ((((input dc).comp dc (b i)).stageAt dc _ _).both
    (((input dc).comp dc (d i)).stageAt dc _ _))

theorem merge (dc : DC M) (a : Fields F) (b : ∀ i, RealMap (F i))
    (c : Fields G) (d : ∀ i, RealMap (G i))
    (e : ∀ i, Brackets (R i) (plus (S k) (S i)) (F i) (G i)) :
    ∃ f g, RealMap f ∧ RealMap g ∧ Brackets (fun x y => ∃ i, R i x y) k f g := by
  obtain ⟨f,h,u⟩ := union_stages dc a b
  obtain ⟨g,l,v⟩ := converse_open dc a b c d h k
  refine ⟨f,g,h,l,fun x => ⟨?_,fun y => ⟨?_,?_⟩⟩⟩
  · apply band_sum (F:=fun i => F i x) (G:=fun i => G i x)
      (fun i => a i (RV.const x)) (fun i => c i (RV.const x)) (fun i => (e i x).1) (stop_spec f k x)
    rintro n r ⟨s,w,t,m,o⟩
    have j := (sample_mem w).same o
    rcases (v _ _).mp m with ⟨p,q⟩|⟨i,p,q,z⟩
    · exact .inl ⟨s,(stageL _ _ _).neg _ _ (j.mono p) q⟩
    exact .inr ⟨i,tll p t,stage_mono t _ (stageL _ _ _ _ _ j q),stage_mono t _ (stageL _ _ _ _ _ j z)⟩
  · rintro ⟨i,p⟩
    obtain ⟨n,r⟩ := (covered _ _ _).mp (( (e i x).2 y).1 p)
    exact stage_open _ ((u x (plus (S i) n) y).mpr
      ⟨i,tll (next _) (leP _ _),stage_mono (leQ _ _) _ r⟩)
  intro t
  let m := stopAt f k x
  by_cases j : stage (f x) 0 m y
  · obtain ⟨i,p,q⟩ := (u x m y).mp j
    obtain ⟨n,r⟩ := (covered _ _ _).mp (((e i x).2 y).2 (fun s => t ⟨i,s⟩))
    let w := Cyl y (plus m n)
    have o := agreeCyl (sample_mem w)
    refine ⟨w,(v _ _).mpr (.inr ?_),own _ _⟩
    unfold Leak
    rw [show lo w = plus m n from length_cyl _ _]
    exact ⟨i,tll p (leP _ _),stageL _ _ _ _ _ o (stage_mono (leP _ _) _ q),
      stageL _ _ _ _ _ o (stage_mono (leQ _ _) _ r)⟩
  refine ⟨Cyl y m,(v _ _).mpr (.inl ⟨?_,(stageL _ _ _).neg _ _ (agreeCyl (sample_mem _)) j⟩),own _ _⟩
  rw [length_cyl]; exact refl _

end IU8114.Transport
