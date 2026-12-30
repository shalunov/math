import IU13BMountPolicyCodeScopedRead
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU11121.Forcing IU11121.Extension
namespace Arena
variable {M : ZFCModel.{0}} {δ κ F d T U W P Q A B D R S π x y l r a z f g h n p w t C H : M.obj}
open IU13B1.NativeGstar IU13B1.NativeGstar.Rule5Mount
namespace Policies
variable {b : GStarAtoms M} {d₀ : Book M}
variable {J K O V I E G L N Y Z X R₀ χ Γ W₀ P₀ X₀ B₀ U₀ V₀ A₀ : M.obj}
variable {Payload Marks rankX Clock append raw ii typ start act pos after pre : M.obj}
variable {k i j u s m a' c h' p' z' x' t' : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 30000000

open IU13B1.RankClock IU13B1.RankClock.Rule5.Frame IU13B1.RankClock.Rule5.Frame.Uniform
namespace NodeCode
variable {Prod Raw Idx Window Free Nm Var Global q α β key : M.obj}

open Rule5.HistoryMark Rule5.Scope
variable {EncName Pool Names namedδ Par Codes FF EL ER ML MR Mk Fl Fr Bdy Sats Tower θ Sat mark : M.obj}

variable {νL : M.obj}

variable {Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par}

variable (e : Equipped a₀ Tree Subtype High Cap)

variable {Worlds νH τ ξ ψ : M.obj}

theorem actual_inaccessible
    (inc : Inaccessible M δ) (lev : levels M δ W) (tr : M.isTrans U) (small : M.sub (M.app W δ) U)
    (ad : M.mem α δ) (r : Rule5.RankInaccessibleAt M U α) :
    Inaccessible M α := by
  obtain ⟨o,⟨a,aa,⟨k,ka⟩,unbounded⟩,bound⟩ := r
  have ord := lev.ordinals inc.1.1 (at_top _ _)
  have reg (b) (ba : M.mem b α) :
      ¬ ∃ f, M.Map f b α ∧ ∀ x, M.mem x α → ∃ i, M.mem i b ∧ (x = M.app f i ∨ M.mem x (M.app f i)) := by
    rintro ⟨f,fm,co⟩
    have fu := small _ (Rule5.rank_map_mem inc lev (ord _ (inc.1.1.1 _ ad _ ba)) (ord _ ad) fm)
    apply (bound _ ba).1
    refine ⟨f,fu,fm,?_⟩
    intro x xa
    obtain ⟨i,ib,lt⟩ := co _ xa
    exact ⟨i,_,ib,(fm.2 _ ib).1,(fm.2 _ ib).2,lt⟩
  have card : M.Card α := by
    refine ⟨o,?_⟩
    rintro b ba ⟨f,fm,_,onto⟩
    apply reg _ ba
    refine ⟨f,fm,?_⟩
    intro x xa
    obtain ⟨i,ib,eq⟩ := onto _ xa
    exact ⟨i,ib,.inl eq.symm⟩
  have aw : ¬ M.mem a M.omega := by
    intro aw
    rcases M.pred _ aw with rfl|⟨j,_,rfl⟩
    · exact M.laws.empty_spec _ ka
    obtain ⟨v,vs,jv⟩ := unbounded _ (at_top M j)
    rcases (M.mem_succ _ _).mp vs with vj|vj
    · exact not_self M j ((ord_mem M.omega_ord aw).2.1 _ (at_top _ _) _ vj _ jv)
    exact not_self M j (vj ▸ jv)
  have wa : M.mem M.omega α := by
    rcases ord_compare M.omega_ord o with h|h
    · exact (aw (h _ aa)).elim
    exact h
  obtain ⟨F,p⟩ := M.relate α α (M.env α) (fun s => s 1 = s 0) (by sets16410)
  change M.Rel α α F (fun i j => j = i) at p
  obtain ⟨fm,_⟩ := p.map (fun _ h => ⟨_,h,rfl,fun _ _ e => e⟩)
  refine ⟨card,wa,⟨card,⟨F,fm,fun _ h => ⟨_,h,.inl (map_at fm ((p.2 _ _ h h).mpr rfl)).symm⟩⟩,reg⟩,?_⟩
  intro b ba
  obtain ⟨p,pu,pow,c,ca,f,_,m,i⟩ := (bound _ ba).2
  have bd := ord _ (inc.1.1.1 _ ad _ ba)
  have eq : p = M.power b := by
    apply M.laws.ext
    intro x
    rw [M.laws.power_spec]
    exact ⟨fun h => (pow _ (tr _ pu _ h)).mp h,
      fun h => (pow _ (small _ (Rule5.rank_subset_mem lev bd h))).mpr h⟩
  subst p
  exact ⟨c,ca,f,m,i⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
