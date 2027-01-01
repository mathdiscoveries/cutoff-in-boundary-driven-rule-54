"""Distance to equilibrium for growing rows, and its lasting oscillation."""
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import csv
import math
import sys

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compute import far_start, swing  # noqa: E402

INK, MUTED = '#191919', '#666666'
SHADES = {17: '#86b6ef', 129: '#2a78d6', 1025: '#104281'}
Q, THETA = 0.2, 0.5


def sweeps(m):
    """The time t_n(theta) for bias 3/5."""
    return math.floor(m * math.log(m) / math.log(1 / Q) + THETA * m)


def inside_window(m):
    """Distance at that time."""
    return far_start(m, Q, sweeps(m))


def main():
    plt.rcParams.update({'font.size': 12, 'text.color': INK,
                         'axes.labelcolor': INK, 'xtick.color': MUTED,
                         'ytick.color': MUTED})
    fig, (left, right) = plt.subplots(1, 2, figsize=(10, 3.3))

    rows = []
    for n, shade in SHADES.items():
        m = n - 1
        unit = m * math.log(m) / math.log(2)
        times = sorted({round(s * unit) for s in np.linspace(0, 2.4, 73)})
        heights = [far_start(m, 0.5, t) for t in times]
        rows += [('left', n, m, 0.5, t, f'{y:.6f}')
                 for t, y in zip(times, heights)]
        left.plot([t / unit for t in times], heights,
                  color=shade, linewidth=2, label=f'n = {n}')
    left.axvline(1, color=MUTED, linewidth=0.9, linestyle=':')
    left.legend(frameon=False, loc='upper right', handlelength=1.4,
                borderaxespad=0.1)
    left.set(xlim=(0, 2.4), ylim=(0, 1.04), yticks=[0, 0.5, 1],
             xlabel='sweeps / (m log m / log 2),  m = n − 1',
             ylabel='distance from start x')
    left.set_title('Bias p = 3/4: the drop sharpens', loc='left', fontsize=13)

    sizes = sorted({round(x) for x in np.geomspace(20, 4000, 64)})
    with ProcessPoolExecutor(6) as pool:
        values = list(pool.map(inside_window, sizes))
    rows += [('right', m + 1, m, Q, sweeps(m), f'{y:.6f}')
             for m, y in zip(sizes, values)]
    right.plot(sizes, values,
               color='#2a78d6', marker='o', markersize=3.6, linewidth=1.2)
    levels = ((math.erf(math.sqrt(1 / 8)), 'lowest limit point', 'top'),
              (math.erf(math.sqrt(swing(Q) / 8)), 'highest limit point',
               'bottom'))
    for level, name, side in levels:
        right.axhline(level, color=MUTED, linewidth=1, linestyle='--')
        right.text(21, level + (0.012 if side == 'bottom' else -0.012), name,
                   va=side, color=INK, fontsize=11)
    right.set_xscale('log')
    right.set(xlim=(19, 4300), ylim=(0.3, 0.71),
              yticks=[0.3, 0.4, 0.5, 0.6, 0.7], xticks=[20, 100, 1000, 4000],
              xlabel='m = n − 1',
              ylabel='distance from start x')
    right.set_xticklabels(['20', '100', '1000', '4000'])
    right.minorticks_off()
    right.set_title('Bias p = 3/5 at sweep $t_n(1/2)$: no limit', loc='left',
                    fontsize=13)
    for axis in (left, right):
        axis.spines[['top', 'right']].set_visible(False)
    fig.text(0.5, 0.015, 'Both panels: updates in the base order, start x with '
             'word w = 1⋯1 and waiting time ρ = 1.\nThe plotted values are '
             'floating-point numbers, saved in figures/distance.csv.',
             ha='center', color=INK, fontsize=11, linespacing=1.25)
    fig.tight_layout(w_pad=3, rect=(0, 0.125, 1, 1))
    fig.savefig(Path(__file__).with_name('distance.png'), dpi=300)
    with open(Path(__file__).with_name('distance.csv'), 'w',
              newline='') as out:
        table = csv.writer(out, lineterminator='\n')
        table.writerow(('panel', 'n', 'm', 'q', 'sweeps', 'distance'))
        table.writerows(rows)


if __name__ == '__main__':
    main()
