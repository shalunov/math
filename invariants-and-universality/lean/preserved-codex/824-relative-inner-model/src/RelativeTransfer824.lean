import RelativeZFC824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

open Indexed UnionCode Approx Game
variable {p : M.obj}

theorem relative_ideal (cp : code M p) :
    let N := model h p
    let j := embedding h p
    let r := parameter h cp.1
    ((∀ x, real M x → ideal M p x) → ∀ x, real N x → ideal N r x) ∧
    (∀ b s, real N b → real N s →
      ((∀ x, real M x → tle M (j.i b) x → I M p x (j.i s)) ↔
       ∀ x, real N x → tle N b x → I N r x s) ∧
      ((∀ x, real M x → tle M (j.i b) x → ¬ I M p x (j.i s)) ↔
       ∀ x, real N x → tle N b x → ¬ I N r x s)) ∧
    (∀ b, real N b →
      ((∀ x, real M x → tle M (j.i b) x → I M p x x) ↔
       ∀ x, real N x → tle N b x → I N r x x)) ∧
    (cone N (fun x => I N r x x) → cone M (fun x => I M p x x)) :=
  ideal_transfer (embedding h p) (inner_code h cp)

theorem relative_selector (cp : code M p) {q d : (model h p).obj}
    (cq : code (model h p) q) (cd : code (model h p) d) :
    let N := model h p
    let j := embedding h p
    let a := parameter h cp.1
    ∃ W E f F, works N W ∧ works M (j.i W) ∧ turns N E ∧ turns M (j.i E) ∧
      represented N q f ∧ represented M (j.i q) F ∧
      Word.allBasic j.inside f ∧ Word.allBasic j.outside F ∧
      (∀ r, real N r → M.app F (j.i r) = j.i (N.app f r)) ∧
      (∀ r S, real N r → strategy N S → describes j.inside W (N.app f r) S →
        strategy M (j.i S) ∧ describes j.outside (j.i W) (M.app F (j.i r)) (j.i S) ∧
        ∀ side, (wins M (j.i E) p (j.i r) (j.i S) side ↔ wins N E a r S side)) ∧
      (∀ side, (∃ c, testCode j.inside W E a d f side c) ∧
        (∃ C, testCode j.outside (j.i W) (j.i E) p (j.i d) F side C) ∧
        rankedSearch j W E a d f F side ∧
        ((¬ counter j.outside (j.i W) (j.i E) p (j.i d) F side) ↔
          ¬ counter j.inside W E a d f side)) ∧
      (chooses j.outside (j.i W) (j.i E) p (j.i d) F ↔
        chooses j.inside W E a d f) :=
  Game.coded_selector_transfer (embedding h p) (inner_code h cp) cq cd

theorem relative_function {f : M.obj} (c : Word.allBasic h f) :
    ∃ p, code M p ∧ represented M p f ∧
      ∃ g, pureZFC (model h p) ∧ Word.allBasic (inner_zf h p) g ∧
        (∀ x, real (model h p) x →
          M.app f (incl h p x) = incl h p ((model h p).app g x) ∧
            ∀ y, real (model h p) y →
              (tle M (incl h p y) (M.app f (incl h p x)) ↔
                tle (model h p) y ((model h p).app g x))) ∧
        ∃ q, code (model h p) q ∧ ∀ x r, real (model h p) x → real (model h p) r →
          (I (model h p) q x r ↔ tle (model h p) r ((model h p).app g x)) := by
  obtain ⟨m,p,cp,t⟩ := (Word.allBasic_iff h f).mp c
  have e : represented M p f := ⟨m,cp,t⟩
  obtain ⟨g,d,k⟩ := (internal_transfer (embedding h p)).2.2.2.2 _ (inner_code h cp) |>.2.2 f e
  have a : codedMap (model h p) g := ⟨d.1,_,d.2⟩
  exact ⟨p,cp,e,g,(relative_inner_zfc h cp).1, (Word.allBasic_iff (inner_zf h p) g).mpr a,
    k,principal_borel (inner_zf h p) a⟩
end Brief824.Relative
