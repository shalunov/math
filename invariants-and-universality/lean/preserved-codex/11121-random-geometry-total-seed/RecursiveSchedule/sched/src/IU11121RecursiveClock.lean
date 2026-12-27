import IU11121RecursiveCardinal
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

theorem tagged (inj : V.AtMost X k) (pr : ProdSet V.toSets k k K)
    (mf : V.Map f K k) (hi : V.InjOn f K) (htag : V.mem t k) :
    ∃ g, V.Map g X k ∧ V.InjOn g X ∧ ∀ x, V.mem x X →
      ∃ z, V.mem z k ∧ V.app g x = V.app f (V.ordered z t) := by
  obtain ⟨h,mh,ih⟩ := inj
  obtain ⟨T,hT⟩ := V.relate X k (push f (push h (V.env t)))
    (fun s => ∃ z p, V.atPair (s 3) (s 0) z ∧ p = V.ordered z (s 4) ∧ V.atPair (s 2) p (s 1))
    (by sets16410)
  have wk (x) (m : V.mem x X) := (prod_mem pr).mpr ⟨(mh.2 _ m).1,htag⟩
  obtain ⟨g,mg,read⟩ := select hT (fun x m => ⟨_,(mf.2 _ (wk _ m)).1,
    _,_,(mh.2 _ m).2,rfl,(mf.2 _ (wk _ m)).2⟩)
  have val (x) (m : V.mem x X) :
      V.app g x = V.app f (V.ordered (V.app h x) t) := by
    obtain ⟨z,p,hz,rfl,y⟩ := read _ m
    change V.atPair h x z at hz
    rw [map_at mh hz]
    exact (map_at mf y).symm
  refine ⟨g,mg,?_,fun _ m => ⟨_,(mh.2 _ m).1,val _ m⟩⟩
  intro x y hx hy eq
  rw [val _ hx,val _ hy] at eq
  exact ih _ _ hx hy (ordered_inj (M := V) (hi _ _ (wk _ hx) (wk _ hy) eq)).1

def Clock (V : ZFCModel.{0}) (k i J f g : V.obj) :=
  V.Map f i k ∧ V.Map g J k ∧ V.InjOn f i ∧ V.InjOn g J ∧
    ∀ x z n, V.atPair f x n → ¬ V.atPair g z n

theorem clock (inf : V.InfiniteCard k) (mi : V.AtMost i k) (mj : V.AtMost J k) :
    ∃ f g, Clock V k i J f g := by
  obtain ⟨K,pr⟩ := V.cartesian k k
  obtain ⟨h,mh,ih⟩ := square (M := V) inf pr
  have sub : V.sub V.omega k := by
    rcases inf.2 with eq|lt
    · rw [eq]; exact fun _ m => m
    exact inf.1.1.1 _ lt
  obtain ⟨f,mf,fi,fr⟩ := tagged mi pr mh ih (sub _ V.laws.infinity.1.1)
  obtain ⟨g,mg,gi,gr⟩ := tagged mj pr mh ih (sub _ (N.num (1 : N V)))
  refine ⟨f,g,mf,mg,fi,gi,?_⟩
  intro x z n u v
  obtain ⟨a,ma,ea⟩ := fr _ (pair_domain mf u).1
  obtain ⟨b,mb,eb⟩ := gr _ (pair_domain mg v).1
  have eq := ea.symm.trans ((map_at mf u).trans ((map_at mg v).symm.trans eb))
  have h' := ih _ _ ((prod_mem (V := V) pr).mpr ⟨ma,sub _ V.laws.infinity.1.1⟩)
    ((prod_mem (V := V) pr).mpr ⟨mb,sub _ (N.num (1 : N V))⟩) eq
  exact Forcing.one_ne V.laws (ordered_inj (M := V) h').2.symm

theorem image_small (mx : V.Map f i k) (si : V.AtMost i w)
    (ev : ∀ y, V.mem y s → ∃ x, V.mem x i ∧ V.app f x = y) :
    V.AtMost s w := by
  obtain ⟨T,hT⟩ := V.relate s i (V.env f) (fun z => V.atPair (z 2) (z 1) (z 0)) (by sets16410)
  refine ZFCModel.trans (disjoint_codes hT ?_ ?_) si
  · intro y my
    obtain ⟨x,hx,rfl⟩ := ev _ my
    exact ⟨_,hx,(mx.2 _ hx).2⟩
  intro a b x _ _ _ h l
  exact (map_at mx h).symm.trans (map_at mx l)

end
end IU11121.Spectra.Recursive
