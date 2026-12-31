import CohenInternal.Matrix
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R V Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

def Dec (P : N M → Real M → Prop) := Two P ∧ Two (fun i x => ¬P i x)

theorem decidable_test (p : Test P) : Dec P := ⟨two_pos p,two_neg p⟩

theorem Dec.congr (u : Dec P) (e : ∀ i x, P i x ↔ Q i x) : Dec Q :=
  ⟨u.1.congr e,u.2.congr fun i x => not_congr (e i x)⟩

theorem Dec.neg (u : Dec P) : Dec (fun i x => ¬P i x) :=
  ⟨u.2,u.1.congr fun _ _ => not_not.symm⟩

theorem Dec.both (u : Dec P) (v : Dec Q) : Dec (fun i x => P i x ∧ Q i x) :=
  ⟨u.1.both v.1,(u.2.either v.2).congr fun i x => by by_cases t : P i x <;> simp [t]⟩

theorem Dec.either (u : Dec P) (v : Dec Q) : Dec (fun i x => P i x ∨ Q i x) :=
  ⟨u.1.either v.1,(u.2.both v.2).congr fun _ _ => not_or.symm⟩

theorem Dec.iff (u : Dec P) (v : Dec Q) : Dec (fun i x => P i x ↔ Q i x) :=
  ((u.both v).either (u.neg.both v.neg)).congr fun i x => by by_cases t : P i x <;> simp [t]

theorem Three.congr {E F : Real M → Prop} (d : Three E) (h : ∀ r, E r ↔ F r) :
    Three F := by
  obtain ⟨_,p,e⟩ := d
  exact ⟨_,p,fun _ => (h _).symm.trans (e _)⟩

theorem universal (p : Two P) : Three (fun r => ∀ i, P i r) := ⟨_,p,fun _ => Iff.rfl⟩

theorem Three.both {E F : Real M → Prop} (d : Three E) (h : Three F) :
    Three (fun r => E r ∧ F r) := by
  obtain ⟨P,p,u⟩ := d
  obtain ⟨Q,q,v⟩ := h
  refine ⟨_,p.both q,fun x => ?_⟩
  simp only [u,v]
  exact ⟨fun a i => ⟨a.1 i,a.2 i⟩,fun b => ⟨fun i => (b i).1,fun i => (b i).2⟩⟩

theorem test_run (p : Op M) (a : Computes (Null M) b) :
    Test (fun i x => bit (run p x) (b i) = 1) :=
  (show Test (fun i x => bit (run p x) i = 1) from ⟨p,fun _ _ => run_spec _ _ _⟩).pre a

theorem test_comp (p q : Op M) (a : Computes (Null M) b) :
    Test (fun i x => bit (run p (run q x)) (b i) = 1) :=
  Test.pull p (A:=fun _ => run q) (test_run q ident.right) a

theorem pos (p : Op M) (a : Computes (Null M) b) :
    Dec (fun i x => bit (run p x) (b i) = 1) :=
  decidable_test (test_run p a)

theorem decide_eq {F G : Real M → Real M}
    (f : Test (fun i x => bit (F x) i = 1)) (g : Test (fun i x => bit (G x) i = 1)) :
    Three (fun r => F r = G r) := by
  apply (universal ((decidable_test f).iff (decidable_test g)).1).congr
  intro r
  constructor
  · exact fun h => Real.by_mem fun i => bit_one.symm.trans ((h i).trans bit_one)
  intro t i
  rw [t]

theorem test_dep (p : Op M) (a : Computes (Null M) b) :
    Test (fun i x => Shows (b i) (run p x)) :=
  Test.every (F:=fun i j x => bit (run p x) (look (b i) j) = 1)
    (test_run p ((a.ap ident.left).look ident.right)) a.left

end CohenWords.Internal
