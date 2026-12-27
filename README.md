# Descartes 数の有限下限と平方数の個数評価

Lean 4.36.0、Mathlib v4.36.0。有限探索と個数評価を独立に証明しています。

## 結論

$m,w$ を奇数の自然数、$w$ を合成数、$\sigma(m)$ を正の約数の和とします。
`Descartes.unique_bounded` は、次の条件を満たす組の一意性を証明します。

$$
\sigma(m)(w+1)=2mw,\quad m\le 10^{16}
$$

この範囲の解は次の一組です。

$$
(m,w)=(9018009,22021).
$$

$m,w$ の互いに素性は仮定していません。$w$ に上限はありません。
既知例についても $m=3003^2=(3\cdot7\cdot11\cdot13)^2$、
$w=19^2\cdot61$、$\sigma(m)=18035199$、$mw=198585576189$ と原典の全条件を証明しました。

原典は [formal-conjectures の固定コミット](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/DescartesNumber.lean) です。
`Example.lean` に [Nat.Composite](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjecturesForMathlib/Data/Nat/Prime/Composite.lean) と原典の3定義を収録しています。元リポジトリの属性とリンターは不要です。`sig_eq` が局所的な約数和と Mathlib の `ArithmeticFunction.sigma 1` を接続します。

| Lean 宣言 | 意味 |
|---|---|
| `Descartes.non_example_bound` | 広い定義で既知の組と異なれば $m>10^{16}$ |
| `DescartesNumber.descartes_non_example_factor_gt_ten_pow_twelve` | 原典と同じ仮定・結論で $m>10^{12}$。専用の計算証明あり |
| `DescartesNumber.descartes_non_example_factor_gt_ten_pow_sixteen` | 原典と同じ仮定で $m>10^{16}$ |
| `DescartesNumber.descartes_number_unique_bounded` | 原典の積 $n=mw$ が $9\cdot10^{16}$ 以下なら $n=198585576189$。$w\ge9$ から従う |
| `Descartes.density_bound` | 実数対数による係数4の個数評価 |
| `Descartes.density_bound_three` | 同じ仮定で係数3に強化 |

上限なしの `DescartesNumber.descartes_number_unique` は未解決です。このリポジトリはその無制限の命題を宣言していません。

## 個数評価

$R_2(X)$ は $1\le a\le X$ のうち、$m=a^2$ について正整数 $w$ が存在し、上の等式を満たす $a$ の個数です。偶数の $a$ も含み、$w$ に合成数条件は課しません。$\Psi(X,Y)$ は同じ区間のうち、全素因子が $Y$ 以下の整数の個数です。整数 $2\le Y\le X$ に対し、

$$
R_2(X)\le \Psi(X,Y)+\frac{X}{Y}
 \left(1+\frac{3\log X}{\log(Y+1)}\right).
$$

`DensityBound.lean` ではさらに、$X/Y$ を $\lfloor X/(Y+1)\rfloor$ に、対数の比をその床にした整数評価を証明しました。
$Y$ より大きい素因子 $q$ を一度だけ除いて $a=cq$ と書きます。$q\mid c$ の場合も含め、約数由来の候補はすべて

$$
c\min\{\sigma(c^2),2c^2\}\le 2c^3
$$

の相異なる大素因子です。実際、$q\nmid c$ のときは既知部分の欠損が正なので $\sigma(c^2)<2c^2$ です。
これ以外の $q$ は隙間補題で高々一つの奇数に絞られます。$k=\lfloor\log_{Y+1} X\rfloor$ とおくと $c<(Y+1)^k$ なので、上の積は $(Y+1)^{3k+1}$ 未満です。従って各 $c$ につき高々 $1+3k$ 候補です。和集合の濃度を上から評価するので、複数の $q$ が使える場合も扱えます。
`DensityLog.lean` が順序体での比較を行い、`DensityReal.lean` が `Real.log` の性質を与えています。

## 証明と探索の接続

| モジュール | 証明内容 |
|---|---|
| Base, Necessity | $d=2m-\sigma(m)>0$、$dw=\sigma(m)$、$d(w+1)=2m$。奇数解での平方性、$d$ の奇性と $d\mid m$、$w\equiv1\pmod4$、$w\ge9$。偶数を含む正の平方数の約数和の奇性 |
| LastPrimeLemma | $m=MN$、$\gcd(M,N)=1$、$N>1$ で $D=2M-S>0$、$S=\sigma(M)$。$w$ と残る各素数は $S/D$ より大きい。$N=q^e$、$e\ge2$、全約数和が奇数のとき、$q\mid S$ または $S/D<q<S/D+3/2$ |
| Ratios | 有理数上で $z=S/D$ と定義し、開区間の両端、約数和比の等式、ベルヌーイの連鎖不等式を分数の形でも証明 |
| Pruning, Interval | $E=S/\gcd(S,M)$ は $Nw$ の約数。$[L,R]$ の素因子を重複込みで除いた積は $w$ の約数。二素数の場合の予算、ベルヌーイ評価、任意の正の下界 $W\le w$ を用いた床付き枝刈り、最後の素数冪に対する二次不等式 |
| Algorithm | 自然数の四則演算、冪、最大公約数と Bool による検証器。外部生成の表は使用しない |
| SearchLoops, Branches | すべての許容素数・指数をループが覆うこと、枝の打ち切りが正しいこと |
| CertifiedSearch | `check_sound` が残りの平方根の最小素因子を冪ごと取り出し、探索深さについて帰納。`bounded` が元の方程式に戻す |
| Certificate12, Certificate14, Segments, Certificate16 | 閉じた真偽値を `decide +kernel` で検証。各剰余類をすべてカバーしたことも証明 |
| Example, Results, Main | 既知例、各範囲の結論、原典に対応する定理 |

比の比較には正の分母を払った整数式を使います。例えば隙間の右端は $2Dq<2S+3D$、二次条件は $Dq^2\le M+S(q+1)$ です。
$R=\lfloor T/\sqrt M\rfloor$ を `room T M = Nat.sqrt (T^2 / M)` と表します。探索は根で $R=T$ とし、$u=p^e$ を取り出すごとに $R$ を $\lfloor R/u\rfloor$ に更新します。

* 最後の素数については、$S$ の素因子と、 $\lfloor S/D\rfloor+1,\lfloor S/D\rfloor+2$ のうち奇数の候補を調べます。$s$ と $n!$ が互いに素なら $2$ から $n$ に約数はありません。この事実で試し割りをまとめて省きます。
* 二素数以上が残る枝では $p^2\le R$ と $pD\le2kM+\lfloor pS/W\rfloor$ を使います。$k$ は $R<p^{k+1}$ を満たす値、$W=\max(9,\lfloor S/D\rfloor+1)$ です。打ち切りはその位置以降の全素因子に共通の下限を使って正当化します。必須約数と二次条件も独立に証明してあり、実行時の枝刈りはこれらを使わずに完走します。
* 複数の素数が残る枝では 2、3、5 の倍数のうち合成数を除き、そのほかの合成数は余分に調べます。真の解の経路では素数性と互いに素性を証明してから約数和の乗法性を使います。余分な試行で解を落とすことはありません。
* 分割点以上に初めて達した既知部分を $(M+S)\bmod k$ で割り当て、以後はその部分木全体を調べます。ここでの $k$ は分割数で、ベルヌーイ評価の指数とは独立です。深さや試行回数の上限に達して探索を続けられなければ検証は失敗します。ベルヌーイ評価の指数を制限内に見つけられない場合はその枝を残します。

## 計算範囲と実測

$T$ は $m$ の平方根の上限です。ノードは即時終了を含む `check` の呼び出しです。単一木では各候補が現れた回数をそのまま数え、重複を取り除いていません。分割時には上位の枝と、担当外のため即時終了するノードも再び数えます。

| $m$ の上限 | $T$ | 単一木ノード | 最後の候補 | 最後の冪試行 | 分割数 | 分割後ノード延べ数 | 計算モジュールのビルド |
|---:|---:|---:|---:|---:|---:|---:|---:|
| $10^{12}$ | $10^6$ | 731 | 591 | 784 | 1 | 731 | 11.730 秒 |
| $10^{14}$ | $10^7$ | 3,130 | 2,281 | 2,794 | 17 | 13,674 | 117.248 秒 |
| $10^{16}$ | $10^8$ | 15,007 | 9,563 | 10,977 | 83 | 252,151 | 874.347 秒 |

`tools/Count.lean` はノード数を測るための独立した計測コードです。素因子の計数では階乗による飛ばしを使わずに試し割りを続けます。計測結果は定理の仮定にも証明にも用いません。時間は依存ライブラリ準備後の実測値です。計算環境の混雑により再実行時には変動します。最初の行は検証器そのもののコンパイルも含みます。

上限 $10^{16}$ の初回実行ではメモリ不足が生じました。最終的に83区分を11ファイルに分けて直列ビルドしました。$10^{18}$ では単一木が78,722ノードに増えます。直前の上限の約5.2倍にあたり、先のメモリ不足も考慮して、この範囲では探索規模だけを計測し、カーネルでの一意性の証明は行っていません。

## 再検証

[Lean 4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0) と [Mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) を固定しています。配布物には依存ライブラリのバイナリを含めていません。通常の elan と Git 環境でリポジトリ直下から実行します。

```bash
export LEAN_NUM_THREADS=1
lake exe cache get
lake build --wfail Descartes.Certificate12
lake build --wfail Descartes.Certificate14
lake build --wfail Descartes.Certificate16
lake build --wfail
lake env lean Audit.lean
lake env lean -s65536 --run tools/Count.lean
```

依存ライブラリの準備後、`bash verify.sh` でビルド、公理監査、件数計測、個別モジュールの再検証を実行できます。メモリ使用量を抑えるため、検証は直列実行を推奨します。最上位の `Descartes.lean` は `Descartes.Main` をインポートするだけです。

### 検証記録

- 全30個の証明・計算モジュールと、インポート専用の `Descartes.lean` がビルド済みです。警告・エラーはともに0件です。
- `logs/axioms.log` に全153件の公開定理の `#print axioms` 出力を収録しました。依存先は `propext`、`Classical.choice`、`Quot.sound` の部分集合です。83区分それぞれを検証した定理は公理に依存しません。新規公理や未証明の宣言は使っていません。
- `logs/leanchecker.log` が個別再検証の記録です。全30モジュールを個別に確認しました。一括起動は異常終了したため、モジュールを指定してプロセスを分けました。
- `logs/base-clean.log` は上限 $10^{14}$ の段階で別ディレクトリから実行した再ビルドです。最終版は検証済みのモジュールを再利用しており、`logs/build.log` の所要時間は計算証明の構築後に行った統合ビルドのものです。
- `logs/12.log`、`logs/14.log`、`logs/16.log` は各範囲のビルド時間、`logs/counts.log` は探索規模の計測結果です。`maxrss_kib` は実行時に観測した子プロセスの最大常駐メモリ量です。計測のためのシェル側の付記は証明に影響しません。
- この検証環境では、固定コミットの Mathlib の既存キャッシュと同版ソースからビルドした不足モジュールをローカルに配置しました。配布用 Lake 設定の検査では `--packages` により同版のローカル依存先を指定しています。ネットワーク経由の新規取得は別工程です。配布用にソースの書き換えは行っていません。

## 先行資料との比較

表の数値は通常因子 $m$ についての各資料の報告です。各資料の定義や検算方法には違いがあります。以下の計算結果を Lean の前提にしていません。

| 資料 | 既知例を除く $m$ の下限 |
|---|---:|
| L. Tóth (2021), [On the Density of Spoof Odd Perfect Numbers](https://arxiv.org/abs/2101.09718) | $m>10^{12}$ |
| N. V. Sulaiman v0.3, [Zenodo 24982398](https://doi.org/10.5281/zenodo.24982398)、[公開資料](https://nihalsulaiman.com/n-prime/odd-perfect/) | $m>2.25\cdot10^{18}$ |
| nprime [OP8](https://github.com/nihalunfc/nprime/blob/main/docs/results/OP8_odd_squares_big.json)、[PR 134](https://github.com/nihalunfc/nprime/pull/134) | $m>9\cdot10^{20}$ |
| AutoPyloter, alien-arithmetic v2.6.0 [第18章](https://github.com/AutoPyloter/alien-arithmetic/blob/e689204b56785f7929b7268547293b1679be1169/docs/18-descartes-sayilari.md) | $m>10^{26}$ |
| 提供資料 Batch 3、`02-descartes/report.md` に記録された C++ 検算 | $m>10^{34}$（Lean 外） |

Batch 3 の $275{,}513{,}914$ ノード、$375{,}060{,}408$ 候補は以前の外部計算の記録です。このリポジトリではその規模の計算は再実行していません。カーネルで確認した通常因子の上限は $10^{16}$ です。

個数評価の比較対象は [solved-conjectures PR 1198 の原稿](https://github.com/vincentkoc/solved-conjectures/blob/d6e6956e22557a360cda2716f9bbc3aefa2ac736/research/wikipedia/descartes-number/SPOOF-DENSITY.md) です。同原稿の $e=2$ の場合の加法項 $27(X/Y)(\log X)^2$ に対し、本実装は $(X/Y)(1+4\log X/\log(Y+1))$ と、係数を3に置き換えた評価の両方を証明しています。
