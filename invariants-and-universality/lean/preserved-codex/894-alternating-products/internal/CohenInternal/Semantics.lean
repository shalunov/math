import CohenInternal.ProjectionTable
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

variable {E E' : M.obj → Prop} {P₁ Q₁ : Real M → Prop}

def Pass (W : Real M) (j i : N M) (P : Real M → Prop) :=
  (bit W i = 1 → Majority (look (hi j) i) P) ∧
  (bit W i ≠ 1 → ∃ r, InCyl r (look (hi j) i) ∧ P r)

def SectionList (W : Real M) (n : N M) (p : Op M) (j : N M) (H : M.obj) :=
  (∀ B : Real M, M.mem B.v (cut H n) ↔ Hits p (graph B) j) ∧
  ∀ i, i < n → ∀ B : Real M, M.mem B.v (cut H i) ↔
    Pass W j i (fun r => M.mem (join B r).v (cut H (S i)))

def Accepted (W : Real M) (n : N M) (p : Op M) (j : N M) (B : Real M) :=
  ∃ H, SectionList W n p j H ∧ M.mem B.v (cut H 0)

def CodeSet (j e : N M) :=
  pick M.empty (fun Y => ∀ z, M.mem z Y ↔
    M.mem z (M.power M.omega) ∧ OpenCode e j (view M z))

theorem codeSetD (j : N M) (e : Num C I) : V C (fun z => CodeSet j (I z)) := by
  apply V.pick (V.const _)
  apply D.all
  let t := V.last C.up
  exact (t.mem (V.last C).up).iff ((t.mem (V.const _)).and
    (openCodeD e.up.up (Num.const _) (RV.view t)))

theorem codeSet_iff (j e : N M) (B : Real M) : M.mem B.v (CodeSet j e) ↔ OpenCode e j B := by
  obtain ⟨Y,y⟩ := sep (M.power M.omega) (openCodeD (Num.const e) (Num.const j) (RV.view (V.root M)))
  have u : CodeSet j e = Y := pick_spec y fun _ t => M.ext _ _ fun z => (t z).trans (y z).symm
  rw [u,y,view_eq,and_iff_right ((M.power_spec _ _).mpr B.sub)]

theorem section_exists {s : N M}
    (endp : ∀ q (B : Real M), OpenCode (look s n) q B ↔ Hits p (graph B) q)
    (g : ∀ i, i < n → Gate W i (look s i) (look s (S i))) (j : N M) :
    ∃ H, SectionList W n p j H ∧
      ∀ i (B : Real M), M.mem B.v (cut H i) ↔ OpenCode (look s i) j B := by
  obtain ⟨H,h⟩ := seq_exists M (f:=fun i => CodeSet j (look s i))
    (codeSetD j ((Num.const _).look (Num.norm (V.root M))))
  have z (i) (B : Real M) : M.mem B.v (cut H i) ↔ OpenCode (look s i) j B := by
    rw [cut,h,codeSet_iff]
  refine ⟨H,⟨fun B => (z _ _).trans (endp _ _),fun i l B => ?_⟩,z⟩
  simp only [z,Pass]
  by_cases b : bit W i = 1
  · rw [(g i l).measure b]
    simp [b]
  rw [(g i l).category b]
  simp [b]

theorem sections_unique (f : SectionList W n p j T) (g : SectionList W n p j U₀) :
    ∀ B : Real M, M.mem B.v (cut T 0) ↔ M.mem B.v (cut U₀ 0) := by
  let L := fun k => ∀ B : Real M, M.mem B.v (cut T k) ↔ M.mem B.v (cut U₀ k)
  have d {Γ : Type u} {C : Ctx M Γ} {I : Γ → N M} (i : Num C I) : D C (fun z => L (I z)) := by
    apply allR
    let b := (RV.view (V.last C)).v
    exact (b.mem (cutD (V.const _) i.up)).iff (b.mem (cutD (V.const _) i.up))
  suffices ∀ k, k ≤ n → L k → L 0 from this n (refl _) fun B => (f.1 B).trans (g.1 B).symm
  intro k
  apply D.ind (r:=fun i => i ≤ n → L i → L 0) _ _ _ k
  · let i := Num.norm (V.root M)
    exact (i.le (Num.const n)).imp ((d i).imp (d (Num.const 0)))
  · exact fun _ h => h
  intro i ih l a
  have v := Sle.mp l
  apply ih (.inr v)
  intro B
  rw [f.2 i v B,g.2 i v B]
  exact congrArg (Pass W j i) (funext fun r => propext (a (join B r))) |>.to_iff

end CohenWords.Internal
