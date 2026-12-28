import IU1772PreserveExhaust
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Preserve
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem high_initial (W : Space M) (om : O ∈ M) (o : Digits O)
    (tm : t ∈ M) (it : Initial M t) (ot : O ⊆ t) : High t t := by
  intro x xt
  by_contra! none
  have xm := W.down tm xt
  have ox := it.1.sub xt
  have sub : t ⊆ insert x x := by
    intro y yt
    rcases it.1.2.2 _ yt _ xt with h|h|h
    · exact mem_insert_iff.mpr (.inr h)
    · exact mem_insert_iff.mpr (.inl h)
    exact (none _ yt h).elim
  have sx : O ⊆ x := by
    intro a ha
    obtain ⟨i,rfl⟩ := (o.2 a).mp ha
    have p := mem_insert_iff.mp (sub (ot (o.mem (i+1))))
    have v := (num_step.{u} i).1
    exact p.elim (fun e => e ▸ v) (fun l => ox.1 _ l _ v)
  have b := add_one W xm xm (identity_below W xm (fun _ h => h)) om o sx
  exact it.2 _ xt (restrict_below W tm (insert_mem W xm xm) xm sub b)

theorem large_square (W : Space M) (H : Hyp M D L) (om : O ∈ M) (o : Digits O)
    (hn : Indexed M n) (init : Initial M n) (on' : O ⊆ n)
    (sq : Below M (prod n n) n) (hr : Indexed M r) (ord : OrdinalSet r) (nr : n ⊆ r) :
    Below M (prod r r) r := by
  induction r using ZFSet.inductionOn with
  | _ r ih =>
    by_cases h : r = n
    · subst r
      exact sq
    have l := ord_cut init.1 ord nr (Ne.symm h)
    by_cases small : ∃ j ∈ r, Below M r j
    · obtain ⟨j,jr,b⟩ := small
      have jm := indexed_part W hr ord jr
      have s : n ⊆ j := by
        rcases ord.2.2 _ l _ jr with a|a|a
        · exact fun _ m => ord.2.1 _ jr _ a _ m
        · exact fun _ m => a ▸ m
        exact (init.2 _ a (restrict_below W hn.1 hr.1 jm.1 nr b)).elim
      have p := ih j jr jm (ord.sub jr) s
      have v := product_bound W hr.1 jm.1 b p
      exact compose_injections W (W.prod hr.1 hr.1) jm.1 hr.1 v
        (identity_below W jm.1 (fun _ => ord.1 _ jr _))
    have ir : Initial M r := ⟨ord,fun _ j m => small ⟨_,j,m⟩⟩
    have high := high_initial W om o hr.1 ir (fun _ m => nr (on' m))
    refine shell_bound W H hr ir high ?_
    intro i ie
    have im := indexed_part W hr ord ie
    have oi := ord.sub ie
    rcases comparable oi init.1 with u|u
    · exact ⟨n,l,init.1,product_bound W im.1 hn.1 (identity_below W im.1 u) sq⟩
    exact ⟨_,ie,oi,ih _ ie im oi u⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Preserve
end
