import Squares621
import IU611PairNat
open IU16410
namespace IU621
universe u

variable {M : Sets.{u}} {a b x y z V F G n i t : M.obj}

theorem ZF.initialMask (h : ZF M) (cl : EClass M M.empty V) (x : M.obj)
    (hn : M.mem n M.omega) : ∃ a, M.mem a V ∧ Near M x n a := by
  obtain ⟨a,ha⟩ := h.sep n (P := fun j => M.mem j x) (fun C _ hj => Ctx.mem hj (C.const _))
  refine ⟨a,(cl _).mpr ⟨(h.power _ _).mpr (fun _ e =>
    h.omegaTrans _ hn _ ((ha _).mp e).1),n,hn,?_⟩,?_⟩
  · intro i _ ni
    exact iff_of_false (h.empty _) (fun e => ni ((ha i).mp e).1)
  · intro i hi
    exact ⟨fun e => (ha i).mpr ⟨hi,e⟩,fun e => ((ha i).mp e).2⟩

theorem ZF.wordIndices (h : ZF M) (cl : EClass M M.empty V) :
    ∃ l r, M.Map l M.omega V ∧ M.Map r M.omega M.omega ∧
      ∀ a n, M.mem a V → M.mem n M.omega →
        ∃ i, M.mem i M.omega ∧ M.app l i = a ∧ M.app r i = n := by
  obtain ⟨p,prod⟩ := h.product V M.omega
  obtain ⟨w,mw,onto⟩ := h.wordList cl prod
  obtain ⟨a,b,ma,mb,pair⟩ := h.projections prod
  obtain ⟨l,ml,el⟩ := h.comp mw ma
  obtain ⟨r,mr,er⟩ := h.comp mw mb
  refine ⟨l,r,ml,mr,?_⟩
  intro u n hu hn
  obtain ⟨i,hi,e⟩ := onto _ ((prod.pair h).mpr ⟨hu,hn⟩)
  have eq := pair _ (mw.2 _ hi).1
  rw [← el _ hi,← er _ hi,e] at eq
  exact ⟨i,hi,h.ordered_inj eq.symm⟩

theorem ZF.maskRead (h : ZF M) (V : M.obj) :
    ∃ u, M.Map u V M.omega ∧ ∀ n, M.mem n M.omega → M.mem (M.singleton n) V →
      M.app u (M.singleton n) = n := by
  let R := fun a n => a = M.singleton n ∨
    (¬ ∃ k, M.mem k M.omega ∧ a = M.singleton k) ∧ n = M.empty
  have dr : D2 M R := by
    intro C a n ha hn
    unfold R Sets.singleton
    refine Ctx.disj (Ctx.pairEq h ha hn hn) (Ctx.conj (Ctx.neg ?_) (Ctx.eq hn (C.const _)))
    apply Ctx.ex
    exact Ctx.conj (Ctx.mem C.head (Ctx.const _ _)) (Ctx.pairEq h (Ctx.lift ha) C.head C.head)
  have det {i j} (e : M.singleton i = M.singleton j) : i = j :=
    (h.single _ _).mp (e ▸ (h.single i i).mpr rfl)
  obtain ⟨u,mu,ev⟩ := h.graph V M.omega dr (by
    intro a _
    by_cases e : ∃ k, M.mem k M.omega ∧ a = M.singleton k
    · obtain ⟨k,hk,rfl⟩ := e
      refine ⟨_,hk,.inl rfl,?_⟩
      rintro z _ (eq|⟨no,_⟩)
      · exact (det eq).symm
      · exact (no ⟨k,hk,rfl⟩).elim
    · refine ⟨_,h.zero,.inr ⟨e,rfl⟩,?_⟩
      rintro z hz (f|⟨_,f⟩)
      · exact (e ⟨z,hz,f⟩).elim
      · exact f)
  exact ⟨u,mu,fun n hn a => (det ((ev _ a).resolve_right
    (fun t => t.1 ⟨n,hn,rfl⟩))).symm⟩

/-- A simultaneously enumerated cylinder basis and cover index. -/
theorem ZF.basis (h : ZF M) :
    ∃ L N I, M.Map L M.omega (Cantor M) ∧ M.Map N M.omega M.omega ∧
      M.Map I M.omega M.omega ∧ ∀ y n i, M.mem n M.omega → M.mem i M.omega →
        ∃ j, M.mem j M.omega ∧ Near M y n (M.app L j) ∧ M.app N j = n ∧ M.app I j = i := by
  obtain ⟨V,cl⟩ := h.hasEclass M.empty
  obtain ⟨l,r,ml,mr,onto⟩ := h.wordIndices cl
  obtain ⟨u,mu,read⟩ := h.maskRead V
  obtain ⟨W,mw,ew⟩ := h.comp mr ml
  obtain ⟨N,mn,en⟩ := h.comp mr mr
  obtain ⟨I,mi,ei⟩ := h.comp mw mu
  have ml' : M.Map l M.omega (Cantor M) :=
    ⟨ml.1,fun _ e => ⟨cl.sub _ (ml.2 _ e).1,(ml.2 _ e).2⟩⟩
  refine ⟨l,N,I,ml',mn,mi,?_⟩
  intro y n i hn hi
  obtain ⟨a,ha,ya⟩ := h.initialMask cl y hn
  have vi : M.mem (M.singleton i) V := by
    refine (cl _).mpr ⟨(h.power _ _).mpr (fun _ e => (h.single _ _).mp e ▸ hi),_,h.next hi,?_⟩
    intro j _ miss
    exact iff_of_false (h.empty j) (fun e => miss (h.succMem.mpr (.inr ((h.single _ _).mp e))))
  obtain ⟨k,hk,ek,tk⟩ := onto _ _ vi hn
  obtain ⟨j,hj,ej,tj⟩ := onto _ _ ha hk
  refine ⟨j,hj,by rw [ej]; exact ya,by rw [en _ hj,tj,tk],?_⟩
  rw [ei _ hj,ew _ hj,tj,ek,read i hi vi]

end IU621
