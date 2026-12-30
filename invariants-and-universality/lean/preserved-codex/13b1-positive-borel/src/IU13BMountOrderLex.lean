import IU13BMountOrderCoordinates
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a d z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

namespace Capacity
open Calculus
variable {b c f h k m v' a' s' t' i' j' : M.obj}

def Earlier (M : ZFCModel.{0}) (a b c i j k : M.obj) :=
  M.mem a i ∨ (a = i ∧ (M.mem b j ∨ (b = j ∧ M.mem c k)))

def Before (M : ZFCModel.{0}) (d f g x y : M.obj) :=
  Earlier M (M.app d x) (M.app f x) (M.app g x) (M.app d y) (M.app f y) (M.app g y)

def ReadBefore (M : ZFCModel.{0}) (P d f g x y : M.obj) :=
  ∃ a, M.mem a P ∧ ∃ b, M.mem b P ∧ ∃ c, M.mem c P ∧
  ∃ i, M.mem i P ∧ ∃ j, M.mem j P ∧ ∃ k, M.mem k P ∧
  graphIn M P d x a ∧ graphIn M P f x b ∧ graphIn M P g x c ∧
  graphIn M P d y i ∧ graphIn M P f y j ∧ graphIn M P g y k ∧ Earlier M a b c i j k

def LexTest (M : ZFCModel.{0}) (P a t : M.obj) :=
  ∃ d, M.mem d P ∧ ∃ u, M.mem u P ∧ OrderedIn M P a d u ∧
  ∃ f, M.mem f P ∧ ∃ g, M.mem g P ∧ OrderedIn M P u f g ∧
  ∃ x, M.mem x P ∧ ∃ y, M.mem y P ∧ OrderedIn M P t x y ∧ ReadBefore M P d f g x y

theorem lex_adm (M : ZFCModel.{0}) : Adm M (fun P u => LexTest M P (u 2) (u 4)) := by
  have v := (member M 11 14).or ((equal M 11 14).and
    ((member M 12 15).or ((equal M 12 15).and (member M 13 16))))
  have a := graphIn_adm_wide M 22 5 9 11 (by decide) (by decide) (by decide)
  have b := graphIn_adm_wide M 22 7 9 12 (by decide) (by decide) (by decide)
  have c := graphIn_adm_wide M 22 8 9 13 (by decide) (by decide) (by decide)
  have i := graphIn_adm_wide M 22 5 10 14 (by decide) (by decide) (by decide)
  have j := graphIn_adm_wide M 22 7 10 15 (by decide) (by decide) (by decide)
  have k := graphIn_adm_wide M 22 8 10 16 (by decide) (by decide) (by decide)
  have t := ((((((a.and (b.and (c.and (i.and (j.and (k.and v)))))).some 16).some 15).some 14).some 13).some 12).some 11
  have u := ordered_wide M 2 5 6 (by decide) (by decide) (by decide)
  have z := ordered_wide M 6 7 8 (by decide) (by decide) (by decide)
  have w := ordered_wide M 4 9 10 (by decide) (by decide) (by decide)
  exact ((u.and (((z.and (((w.and t).some 10).some 9)).some 8).some 7)).some 6).some 5
end Capacity
end IU13B1.Neeman
