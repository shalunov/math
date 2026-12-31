import CohenAssembly.Limsup
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace CohenAssembly
open LeastPredecessor.Internal
open Classical Computes RR.Internal FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {Γ : Type u} {C : Ctx M Γ} {o a b c f : Fn M}
variable {x y A B U V W r s K G : Real M} {i j k l n m d w v h t q : N M}
open IU8114.Finite

variable {P : N M → N M → Real M → Prop} {e : N M}
open CohenInternal
open RR.Internal.Listing.Lottery.Shift
variable {a₀ b₀ u₀ p₀ : N M} {α β γ δ ε ζ η : Fn M}

def programBad (B G : Real M) (p : N M) :=
  fails (lo p) (lo (hi p)) (lo (hi (hi p))) (hi (hi (hi p))) B G

def exceptional (B G x : Real M) := ∃ p, programBad B G p x

def diffuse (B : Real M) (p : N M) (G : Real M) :=
  ¬Thin (fun x => InCyl x (lo p) ∧ ¬programBad B G (hi p) x) (margin (lo p))

theorem diffuseD (B : Real M) : ChoiceDef M (diffuse B) := by
  intro Γ C I X p g
  apply D.neg
  apply D.exR
  let W := RV.view (IU823FO.V.last C)
  let m := p.lo.lo.s.s.s.s
  apply D.and (boundD W m.up)
  apply D.allR
  let z := RV.view (IU823FO.V.last C.up)
  let i := p.hi.up.up
  exact ((inCylD z p.lo.up.up).and (failsD i.lo i.hi.lo i.hi.hi.lo i.hi.hi.hi
    (RV.const _) g.up.up z).neg).imp (openD W.up m.up.up z)

theorem diffuse_residual (B : Real M) (ad : AD M) :
    residual (fun G => ∀ p, diffuse B p G) := by
  apply residual_all ad (diffuseD B)
  intro p
  let i := hi p
  apply (residual_typical (lo i) (lo (hi i)) (lo (hi (hi i))) B (lo p)).map
  exact fun G h a => limsup_contradiction ad h a

theorem programBadD (B G : Real M) : ChoiceDef M (programBad B G) :=
  fun i x => failsD i.lo i.hi.lo i.hi.hi.lo i.hi.hi.hi (RV.const _) (RV.const _) x

theorem exceptionalR (B G : Real M) : Region M (exceptional B G) := by
  intro Γ C X x
  apply D.exN
  exact programBadD _ _ (Num.norm (IU823FO.V.last _)) x.up

theorem all_failures_thin (ad : AD M) (g : ∀ p, diffuse B p G) (k : N M) :
    Thin (exceptional B G) k := by
  apply thin_sum ad (programBadD B G)
  intro i
  apply Classical.byContradiction
  intro a
  have r : Region M (programBad B G i) := fun x => programBadD _ _ (Num.const i) x
  obtain ⟨w,v⟩ := localize ad r a
  have q := g (cp w i)
  simp only [diffuse,lo_cp,hi_cp] at q
  exact q v

theorem exceptional_small (ad : AD M) (g : ∀ p, diffuse B p G) :
    ∃ E, Small E ∧ ∀ x, exceptional B G x → AllOpen E x := by
  have d : ChoiceDef M (fun _ => exceptional B G) := fun _ x => exceptionalR B G x
  obtain ⟨H,h⟩ := real_choice (P:=fun i => Cost (exceptional B G) i) ad
    (fun i v => IU821FO.costD (F:=fun _ => exceptional B G) d i i v)
    (all_failures_thin ad g)
  let u := Num.norm (IU823FO.V.root M)
  obtain ⟨E,e⟩ := mark_set (fun i w => Mark (entry M H i) i w)
    (markD (entryD (IU823FO.V.const _) u.lo) u.lo u.hi)
  refine ⟨E,(small_iff _).mpr ?_,fun x r i => ?_⟩
  · intro i n
    have v : Hit E i n = Hit (entry M H i) i n := by funext w; simp only [Hit,e]
    rw [charge,v]
    exact (bound_iff _ _).mp (h i).1 n
  obtain ⟨w,v,c⟩ := (h i).2 _ r
  exact ⟨w,(e _ _).mpr v,c⟩

end CohenAssembly
