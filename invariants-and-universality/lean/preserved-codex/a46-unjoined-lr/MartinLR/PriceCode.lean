import Lean.PrivateName
import MartinLR.FirstRow
import FirstJump.ObservedProgram
import MartinLR.Grid.Scheduler
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Replay
open Classical Computes Hyp
open MartinLR.Grid.Schedule.Replay (Catalogue)
open MartinLR.Grid.Schedule.Replay
open FirstJump.Minima.Internal (RandomMinimum)
universe u
variable {M : Model.{u}} {w x y z r s t m P K : Real M} {i j k l d n e g : N M}
variable {Γ : Type u} {A : Ctx M Γ} {X Y Z : Γ → Real M} {I J : Γ → N M}
variable {F : Real M → M.obj} {f h : Fn M}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
open IU8114.Finite FirstJump.ObservedProgram
open RR.Internal.Representation (fixed_comp)
open RR.Internal.Listing (blank)

local macro "obs45% " n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `FirstJump.ObservedProgram
    (`FirstJump.ObservedProgram ++ n.getId)))

/-- One instruction index reads a fixed function over every tape whose
even column is w. A.4.5's private fixed-index lemmas are referenced
directly by the local notation above. -/
def WithBase (w : Real M) (f : Fn M) := ∃ e, ∀ t, Implements (join w t) e f

theorem withBaseD {B : Γ → Fn M} (w : Real M) (a : FnV A B) :
    D A (fun z => WithBase w (B z)) := by
  apply D.exN; apply D.allR; apply D.allN; apply D.allN
  let e := (Num.norm (V.last A)).up.up.up
  let r := (RV.view (V.last A.up)).up.up
  let i := (Num.norm (V.last A.up.up)).up
  let y := Num.norm (V.last A.up.up.up)
  exact (Program.evalD ((RV.const w).join r) e i y).iff ((a.up.up.up.up.call i).eq y)

theorem with_base (a : Computes (bit w) f) : WithBase w f := by
  obtain ⟨T,j⟩ := sep (M.power (M.power (M.power M.omega)))
    (p:=fun z => WithBase w (val M z)) (withBaseD w (FnV.rd (V.root _)))
  have q (g) : Table T g ↔ Inside g ∧ WithBase w g := by
    constructor
    · rintro ⟨z,m,b⟩
      exact ⟨⟨z,b⟩,b.fun_eq ▸ ((j z).mp m).2⟩
    rintro ⟨⟨z,b⟩,p⟩
    exact ⟨z,(j z).mpr ⟨graph_bound b,by rwa [b.fun_eq]⟩,b⟩
  apply ((q f).mp (a.2 T ?_)).2
  intro p u step
  apply (q p).mpr
  refine ⟨u,?_⟩
  rcases step with rfl|rfl|⟨n,rfl⟩|⟨g,v,s⟩|⟨g,h,v,b,s⟩|⟨g,h,l,v,b,z,rfl⟩
  · obtain ⟨e,h⟩ := (obs45% independent) (show Computes (bit (blank M)) ev from ident.add ident)
    refine ⟨Finite.comp (ask M) e,fun t => ?_⟩
    have b : Implements (join w t) (ask M) (bit (join w t)) :=
      (obs45% fixed_baseCode) (rule_ask _)
    have r := fixed_comp b (h (join w t))
    have e : (fun i => bit (join w t) (ev i)) = bit w := funext fun i => (join_spec _ _ i).1
    rw [e] at r; exact r
  · exact ⟨arg M,fun _ => (obs45% fixed_baseCode) (rule_arg _)⟩
  · exact ⟨Finite.const n,fun _ => (obs45% fixed_baseCode) (fun t => rule_const _ t n)⟩
  · obtain ⟨e,d⟩ := ((q g).mp v).2
    rcases s with rfl|rfl|rfl|r
    · exact ⟨incr e,fun t => (obs45% fixed_unary) (d t) S (fun r => rule_incr _ r e)⟩
    · exact ⟨projL e,fun t => (obs45% fixed_unary) (d t) lo (fun r => rule_projL _ r e)⟩
    · exact ⟨projR e,fun t => (obs45% fixed_unary) (d t) hi (fun r => rule_projR _ r e)⟩
    exact ⟨search e,fun t => (obs45% fixed_search_code) (d t) r⟩
  · obtain ⟨_,e,d⟩ := (q g).mp v
    obtain ⟨c,j,y⟩ := (q h).mp b
    rcases s with rfl|rfl|rfl
    · exact ⟨Finite.comp e j,fun t => fixed_comp (d t) (y t)⟩
    · exact ⟨Finite.pair e j,fun t => (obs45% fixed_pair_code) (d t) (y t)⟩
    exact ⟨prec e j,fun t => (obs45% fixed_rec_code) (d t) (y t) u c⟩
  obtain ⟨_,e,d⟩ := (q g).mp v
  obtain ⟨_,j,y⟩ := (q h).mp b
  obtain ⟨_,k,r⟩ := (q l).mp z
  exact ⟨branch e j k,fun t => (obs45% fixed_branch_code) (d t) (y t) (r t)⟩

def oddWord (i : N M) := IU823FO.tab (lo (lo i))
  (fun j => IU823FO.look (hi i) (S (ev j)))

theorem oddWord_read (w t : Real M) (i : N M) :
    oddWord (cp i (Cyl (join w t) (ev (lo i)))) = Cyl t (lo i) := by
  rw [oddWord,lo_cp,hi_cp,Cyl,Cyl]
  have h : Inside (fun j => IU823FO.look (IU823FO.tab (ev (lo i)) (bit (join w t))) (S (ev j))) :=
    ((kon (o:=bit w) _).look (ident.add ident).succ).1
  apply Cubical.tab_eq h (bitIn t)
  intro j l
  rw [look_tab (bitIn _) (Sle.mp (show S (S (ev j)) ≤ ev (lo i) from ?_))]
  · exact (join_spec _ _ j).2
  have t := sum_mono (Sle.mpr l) (Sle.mpr l)
  rwa [sp,ps] at t

theorem price_code {L : Weighted.Table M} (a : Weighted.Effective w L) :
    ∃ e, ∀ t, Weighted.Codes (join w t) (fun n s => L (Cyl t n) s) e := by
  let i := ident (o:=bit w)
  have d : Computes (bit w) oddWord :=
    Computes.tab (r:=fun i j => IU823FO.look (hi i) (S (ev j))) i.left.left
      (i.left.right.look (i.right.add i.right).succ)
  let g := a.read d i.left.right.left
  have test := Check.lt i.left.right.right
    ((a.read d i.left.right.left.succ).cut (g.add g))
  obtain ⟨b,h⟩ := with_base test
  obtain ⟨p,u⟩ := (obs45% prefixes) M
  obtain ⟨c,v⟩ := (obs45% independent)
    (show Computes (bit (blank M)) (fun i => ev (lo i)) from ident.left.add ident.left)
  refine ⟨Finite.comp b (Finite.pair (arg M) (Finite.comp p c)),fun t n l j => ?_⟩
  have z : Implements (join w t) (arg M) id := (obs45% fixed_baseCode) (rule_arg _)
  have y := fixed_comp (h t) ((obs45% fixed_pair_code) z (fixed_comp (u _) (v _)))
  change Out (join w t) _ (cp n (cp l j)) 0 ↔ _
  have E : oddWord (cp (cp n (cp l j)) (Cyl (join w t) (ev n))) = Cyl t n := by
    simpa only [lo_cp] using oddWord_read w t (cp n (cp l j))
  have q := y (cp n (cp l j)) 0
  simp only [id,zero_test,E,lo_cp,hi_cp] at q
  exact q

end MartinLR.Replay
