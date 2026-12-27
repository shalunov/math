import I8111Boolean

/-! Trees as internal pairs, quantified over without restricting the size of any alphabet. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 5100
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e j o α β : Γ → M.obj} {i l' : Γ → N M}
variable {T T₀ T₁ : Tree M} {r : Prop} {K : M.obj} {A B F G H L J P Q R U W X Y a b f g h p q s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}

variable {R S₀ S₁ : Γ → Tree M}


theorem powD (a : V C u) : V C (fun i => M.power (u i)) := by
  apply V.spec (r:=fun i x => ∀ z, M.mem z x ↔ M.sub z (u i))
  · apply D.all
    exact ((V.last _).mem (V.last _).up).iff (Reach.subD (V.last _) a.up.up)
  intro i x
  exact ⟨fun h => M.ext _ _ fun z => (h z).trans (M.power_spec _ _).symm,
    by rintro rfl; exact M.power_spec _⟩

def Presents (M : Model.{u}) (A B : M.obj) :=
  (∀ f, M.mem f B → ∃ n : N M, Maps M n.v A f) ∧ M.mem M.empty B ∧
  (∀ f, M.mem f B → ∀ n : N M, n ≤ lengthAt M A f → M.mem (cut f n) B) ∧
  ∀ f, M.mem f B → ∃ x, M.mem x A ∧ M.mem (snoc f (lengthAt M A f) x) B

theorem presentsD (a : V C u) (b : V C v) :
    D C (fun i => Presents M (u i) (v i)) := by
  let f := V.last C
  let x := V.last C.up
  let n := Num.norm x
  let l := lengthD a.up f
  apply D.and
  · apply D.all
    apply D.imp (f.mem b.up)
    apply D.exN
    exact mapsD n.v a.up.up f.up
  apply D.and ((V.const _).mem b)
  apply D.and
  · apply D.all
    apply D.imp (f.mem b.up)
    apply D.allN
    exact (n.le l.up).imp ((cutD f.up n).mem b.up.up)
  apply D.all
  apply D.imp (f.mem b.up)
  apply D.ex
  exact (x.mem a.up.up).and ((snocD f.up l.up x).mem b.up.up)

def treeCode (T : Tree M) := M.ordered T.alphabet T.nodes

def unpack (M : Model.{u}) (z : M.obj) : Tree M :=
  if h : Presents M (firstObj M z) (secondObj M z)
  then ⟨_,_,h.1,h.2.1,h.2.2.1,h.2.2.2⟩ else ordinary M

theorem unpack_code (T : Tree M) : unpack M (treeCode T) = T := by
  have h : Presents M T.alphabet T.nodes := ⟨T.finite,T.root,T.closed,T.pruned⟩
  simp only [unpack,treeCode,fst_pair,snd_pair,dite_eq_left h]

structure TV (C : Ctx M Γ) (R : Γ → Tree M) : Prop where
  alphabet : V C (fun i => (R i).alphabet)
  nodes : V C (fun i => (R i).nodes)

theorem TV.fixed (T : Tree M) : TV C (fun _ => T) := ⟨V.const _,V.const _⟩
theorem TV.up (a : TV C R) : TV C.up (fun i => R i.1) := ⟨a.alphabet.up,a.nodes.up⟩

theorem unpackD (a : V C u) : TV C (fun i => unpack M (u i)) := by
  let x := IU8111.fstD a
  let y := IU8111.sndD a
  let b := presentsD x y
  have e : (fun i => (unpack M (u i)).alphabet) = (fun i =>
      if Presents M (firstObj M (u i)) (secondObj M (u i)) then firstObj M (u i) else (ordinary M).alphabet) := by
    funext i; unfold unpack; split <;> rfl
  have f : (fun i => (unpack M (u i)).nodes) = (fun i =>
      if Presents M (firstObj M (u i)) (secondObj M (u i)) then secondObj M (u i) else (ordinary M).nodes) := by
    funext i; unfold unpack; split <;> rfl
  constructor
  · rw [e]; exact V.ite b x (V.const _)
  rw [f]; exact V.ite b y (V.const _)

theorem allTree {P : Γ → Tree M → Prop}
    (a : D C.up (fun i => P i.1 (unpack M i.2))) : D C (fun i => ∀ T, P i T) := by
  apply (D.all (r:=fun i x => P i (unpack M x)) a).congr
  exact fun _ => ⟨fun h T => unpack_code T ▸ h (treeCode T),fun h _ => h _⟩

theorem exTree {P : Γ → Tree M → Prop}
    (a : D C.up (fun i => P i.1 (unpack M i.2))) : D C (fun i => ∃ T, P i T) := by
  apply (D.ex (r:=fun i x => P i (unpack M x)) a).congr
  exact fun _ => ⟨fun ⟨_,h⟩ => ⟨_,h⟩,fun ⟨T,h⟩ => ⟨treeCode T,by rwa [unpack_code]⟩⟩

end IU8111DC.TreeGame.Challenge
